import HOmega.Theory

namespace HOmega

/-- Rules on closed terms. Only a root β-contraction is required as an axiom. -/
structure Model (R : T → T → Prop) : Prop where
  refl : ∀ {p : T}, p.Ground → R p p
  symm : ∀ {p q}, R p q → R q p
  trans : ∀ {p q r}, R p q → R q r → R p r
  ctx : ∀ {p q c : T}, R p q → c.Closed → R (c.fill p) (c.fill q)
  beta : ∀ {b u : T}, (.lam b ⬝ u).Ground → R (.lam b ⬝ u) (b.inst u)
  uns : ∀ {p q : T}, p.Ground → q.Ground → ¬Sol p → ¬Sol q → R p q
  omega : ∀ {p q : T}, p.Ground → q.Ground →
    (∀ x : T, x.Ground → R (p ⬝ x) (q ⬝ x)) → R p q

variable {R : T → T → Prop} {p q r u b : T} {σ : Nat → T}

theorem T.scope_bound (p : T) : ∃ n, p.Scoped n := by
  induction p with
  | atom => exact ⟨0, trivial⟩
  | var i => exact ⟨i+1, Nat.lt_succ_self _⟩
  | lam b ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n,h.mono (Nat.le_succ n)⟩
  | app p q hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hn⟩ := hq
    exact ⟨max m n,hm.mono (Nat.le_max_left m n),hn.mono (Nat.le_max_right m n)⟩

theorem T.Pure.sub_ground (hp : p.Pure) (hσ : ∀ i, (σ i).Ground) : (p.sub σ).Ground := by
  obtain ⟨n,hn⟩ := p.scope_bound
  exact ⟨hn.sub (fun i _ => (hσ i).closed),hp.sub (fun i => (hσ i).pure)⟩

theorem T.inst_up (b u : T) (σ : Nat → T) : (b.sub (up σ)).inst u = b.sub (ext u σ) := by
  rw [inst, sub_sub]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ j => exact inst_ren_succ _ _

namespace Model

variable (m : Model R)
include m

theorem left (h : R p q) (hu : u.Ground) : R (p ⬝ u) (q ⬝ u) := by
  simpa only [T.fill_app, T.fill_atom, hu.pure.fill] using
    m.ctx (c := .atom ⬝ u) h ⟨trivial,hu.closed⟩

theorem right (h : R p q) (hu : u.Ground) : R (u ⬝ p) (u ⬝ q) := by
  simpa only [T.fill_app, T.fill_atom, hu.pure.fill] using
    m.ctx (c := u ⬝ .atom) h ⟨hu.closed,trivial⟩

theorem beta_sub (hb : b.Pure) (hσ : ∀ i, (σ i).Ground) (hu : u.Ground) :
    R ((T.lam b).sub σ ⬝ u) (b.sub (ext u σ)) := by
  rw [← T.inst_up]
  exact m.beta (((show (T.lam b).Pure from hb).sub_ground hσ).app hu)

theorem lam_sub (hp : p.Pure) (hq : q.Pure)
    (h : ∀ τ : Nat → T, (∀ i, (τ i).Ground) → R (p.sub τ) (q.sub τ))
    (hσ : ∀ i, (σ i).Ground) : R ((T.lam p).sub σ) ((T.lam q).sub σ) := by
  apply m.omega (T.Pure.sub_ground (p := .lam p) hp hσ) (T.Pure.sub_ground (p := .lam q) hq hσ)
  intro x hx
  apply m.trans (m.beta_sub hp hσ hx)
  refine m.trans (h (ext x σ) ?_) (m.symm (m.beta_sub hq hσ hx))
  rintro (_|i)
  · exact hx
  · exact hσ i

/-- Arbitrarily deep βη contractions hold after every closing substitution. -/
theorem one_sub (h : One none p q) (hp : p.Pure) (hσ : ∀ i, (σ i).Ground) :
    R (p.sub σ) (q.sub σ) := by
  induction h generalizing σ with
  | delta h => contradiction
  | beta =>
    rw [T.sub_inst]
    exact m.beta (hp.sub_ground hσ)
  | @eta p =>
    have hq := (T.pure_ren p Nat.succ).mp hp.1
    apply m.omega (hp.sub_ground hσ) (hq.sub_ground hσ)
    intro x hx
    simpa only [T.sub_app,T.sub_var,T.sub_ren,ext_succ,ext_zero] using
      m.beta_sub (b := p.ren Nat.succ ⬝ .var 0) hp hσ hx
  | lam e ih => exact m.lam_sub hp (e.pure hp) (fun _ h => ih hp h) hσ
  | left _ ih => exact m.left (ih hp.1 hσ) (T.Pure.sub_ground hp.2 hσ)
  | right _ ih => exact m.right (ih hp.2 hσ) (T.Pure.sub_ground hp.1 hσ)

theorem one (hp : p.Ground) (h : One none p q) : R p q := by
  have e := m.one_sub h hp.pure (σ := fun _ => p) (fun _ => hp)
  rwa [hp.closed.sub,(h.ground hp).closed.sub] at e

theorem red (hp : p.Ground) (h : Red none p q) : R p q := by
  induction h with
  | refl => exact m.refl hp
  | step e _ ih => exact m.trans (m.one hp e) (ih (e.ground hp))

theorem sound (h : H p q) : R p q := by
  induction h with
  | red hp e => exact m.red hp e
  | uns hp hq u v => exact m.uns hp hq u v
  | symm _ ih => exact m.symm ih
  | trans _ _ h k => exact m.trans h k
  | ctx _ hc ih => exact m.ctx ih hc
  | omega hp hq _ ih => exact m.omega hp hq ih

end Model

theorem H.model : Model H where
  refl := H.refl
  symm := H.symm
  trans := H.trans
  ctx := H.ctx
  beta h := H.red h (.single .beta)
  uns := H.uns
  omega := H.omega

theorem H.iff_models : H p q ↔ ∀ R, Model R → R p q :=
  ⟨fun h _ m => m.sound h, fun h => h H H.model⟩

/-- Equate open expressions when all simultaneous closing instances agree. -/
def OpenEq (R : T → T → Prop) (p q : T) : Prop :=
  p.Pure ∧ q.Pure ∧ ∀ σ : Nat → T, (∀ i, (σ i).Ground) → R (p.sub σ) (q.sub σ)

theorem OpenEq.closed_iff (hp : p.Ground) (hq : q.Ground) : OpenEq R p q ↔ R p q := by
  constructor
  · intro h
    have e := h.2.2 (fun _ => p) (fun _ => hp)
    rwa [hp.closed.sub,hq.closed.sub] at e
  · intro h
    refine ⟨hp.pure,hq.pure,fun σ _ => ?_⟩
    rwa [hp.closed.sub,hq.closed.sub]

/-- λ-theories on open terms. An ω-inference tests each closed argument. -/
structure OpenModel (R : T → T → Prop) : Prop where
  refl : ∀ {p : T}, p.Pure → R p p
  symm : ∀ {p q}, R p q → R q p
  trans : ∀ {p q r}, R p q → R q r → R p r
  app : ∀ {p q u v}, R p q → R u v → R (p ⬝ u) (q ⬝ v)
  lam : ∀ {p q}, R p q → R (.lam p) (.lam q)
  sub : ∀ {p q} {σ : Nat → T}, R p q → (∀ i, (σ i).Pure) → R (p.sub σ) (q.sub σ)
  beta : ∀ {b u : T}, b.Pure → u.Pure → R (.lam b ⬝ u) (b.inst u)
  uns : ∀ {p q : T}, p.Ground → q.Ground → ¬Sol p → ¬Sol q → R p q
  omega : ∀ {p q : T}, p.Pure → q.Pure →
    (∀ x : T, x.Ground → R (p ⬝ x) (q ⬝ x)) → R p q

theorem Model.open_model (m : Model R) : OpenModel (OpenEq R) where
  refl hp := ⟨hp,hp,fun _ a => m.refl (hp.sub_ground a)⟩
  symm h := ⟨h.2.1,h.1,fun _ a => m.symm (h.2.2 _ a)⟩
  trans h k := ⟨h.1,k.2.1,fun _ a => m.trans (h.2.2 _ a) (k.2.2 _ a)⟩
  app h k := ⟨⟨h.1,k.1⟩,⟨h.2.1,k.2.1⟩,fun _ a =>
    m.trans (m.left (h.2.2 _ a) (k.1.sub_ground a)) (m.right (k.2.2 _ a) (h.2.1.sub_ground a))⟩
  lam h := ⟨h.1,h.2.1,fun _ a => m.lam_sub h.1 h.2.1 h.2.2 a⟩
  sub h e := by
    refine ⟨h.1.sub e,h.2.1.sub e,fun σ a => ?_⟩
    rw [T.sub_sub,T.sub_sub]
    exact h.2.2 _ (fun i => (e i).sub_ground a)
  beta hb hu := ⟨⟨hb,hu⟩,hb.inst hu,fun _ a => m.one_sub .beta ⟨hb,hu⟩ a⟩
  uns hp hq f g := (OpenEq.closed_iff hp hq).mpr (m.uns hp hq f g)
  omega hp hq k := by
    refine ⟨hp,hq,fun σ a => m.omega (hp.sub_ground a) (hq.sub_ground a) ?_⟩
    intro x hx
    simpa only [T.sub_app,hx.closed.sub] using (k x hx).2.2 σ a

/-- Sensibility also identifies open terms whose closing instances are all unsolvable. -/
theorem OpenEq.uns (m : Model R) (hp : p.Pure) (hq : q.Pure)
    (f : ∀ σ : Nat → T, (∀ i, (σ i).Ground) → ¬ Sol (p.sub σ))
    (g : ∀ σ : Nat → T, (∀ i, (σ i).Ground) → ¬ Sol (q.sub σ)) :
    OpenEq R p q :=
  ⟨hp,hq,fun σ a => m.uns (hp.sub_ground a) (hq.sub_ground a) (f σ a) (g σ a)⟩

namespace OpenModel
variable (m : OpenModel R)
include m

theorem fill (h : R p q) (c : T) : R (c.fill p) (c.fill q) := by
  induction c with
  | atom => exact h
  | var i => exact m.refl (p := .var i) trivial
  | lam _ ih => exact m.lam ih
  | app _ _ a b => exact m.app a b

theorem model : Model R where
  refl hp := m.refl hp.pure
  symm := m.symm
  trans := m.trans
  ctx h _ := m.fill h _
  beta h := m.beta h.pure.1 h.pure.2
  uns := m.uns
  omega hp hq k := m.omega hp.pure hq.pure k

/-- Shift the outer variables and apply to index zero to remove a matching binder. -/
theorem unbind (hp : p.Pure) (hq : q.Pure) (h : R (.lam p) (.lam q)) : R p q := by
  let lift := fun i => T.var (i+1)
  have hl : ∀ i, (lift i).Pure := fun _ => trivial
  have drop (b : T) (hb : b.Pure) : R ((T.lam b).sub lift ⬝ .var 0) b := by
    have a : (b.sub (up lift)).Pure := T.Pure.sub (x := .lam b) hb hl
    have r := m.beta (u := .var 0) a trivial
    have eq : ext (.var 0) lift = T.var := by
      funext i
      cases i <;> rfl
    rw [T.inst_up,eq,T.sub_id] at r
    exact r
  exact m.trans (m.symm (drop p hp))
    (m.trans (m.app (m.sub h hl) (m.refl (p := .var 0) trivial)) (drop q hq))

private theorem sound_at (n : Nat) (h : OpenEq H p q)
    (hp : p.Scoped n) (hq : q.Scoped n) : R p q := by
  induction n generalizing p q with
  | zero =>
    exact m.model.sound ((OpenEq.closed_iff ⟨hp,h.1⟩ ⟨hq,h.2.1⟩).mp h)
  | succ n ih =>
    apply m.unbind h.1 h.2.1
    apply m.omega (p := .lam p) (q := .lam q) h.1 h.2.1
    intro x hx
    have e : ∀ i, (ext x T.var i).Pure := by
      rintro (_|i)
      · exact hx.pure
      · trivial
    have k := ih (H.model.open_model.sub h e)
      (hp.inst (hx.closed.scoped n)) (hq.inst (hx.closed.scoped n))
    exact m.trans (m.beta h.1 hx.pure) (m.trans k (m.symm (m.beta h.2.1 hx.pure)))

theorem sound (h : OpenEq H p q) : R p q := by
  obtain ⟨n,hp⟩ := p.scope_bound
  obtain ⟨k,hq⟩ := q.scope_bound
  exact m.sound_at (max n k) h (hp.mono (Nat.le_max_left n k)) (hq.mono (Nat.le_max_right n k))

end OpenModel

theorem H.open_iff : OpenEq H p q ↔ ∀ R, OpenModel R → R p q :=
  ⟨fun h _ m => m.sound h,fun h => h (OpenEq H) H.model.open_model⟩

theorem H.closed_iff_open (hp : p.Ground) (hq : q.Ground) :
    H p q ↔ ∀ R, OpenModel R → R p q :=
  (OpenEq.closed_iff hp hq).symm.trans H.open_iff

end HOmega
