module

public import Scott.SyntaxBeta

@[expose] public section

/-! Factor β reduction into weak-head steps followed by reductions
away from the head. This also characterizes heads that never expose a λ. -/

namespace Scott

/- A parallel substitution pays the cost of its argument at each surviving use.
Consequently removing a head contraction costs at least one unit, even when it
duplicates another parallel contraction. -/
namespace HeadCost

def push (m : Nat) (ρ : Nat → Nat) : Nat → Nat
  | 0 => m
  | i+1 => ρ i

inductive WP : (Nat → Nat) → Nat → T → T → Prop where
  | var {ρ i} : WP ρ (ρ i) (.var i) (.var i)
  | lam {ρ n b b'} : WP (push 0 ρ) n b b' → WP ρ (n+1) (.lam b) (.lam b')
  | app {ρ n m p p' q q'} :
    WP ρ n p p' → WP ρ m q q' → WP ρ (n+m+1) (p ⬝ₜ q) (p' ⬝ₜ q')
  | beta {ρ n m b b' u u'} : WP (push m ρ) n b b' → WP ρ m u u' →
    WP ρ (n+1) (.lam b ⬝ₜ u) (b'.inst u')

variable {ρ τ : Nat → Nat} {p q v t b b' u u' : T} {m n : Nat}

theorem WP.par (h : WP ρ n p q) : Par p q := by
  induction h with
  | var => exact .var
  | lam _ ih => exact .lam ih
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | beta _ _ ih₁ ih₂ => exact .beta ih₁ ih₂

theorem existsWP (h : Par p q) (ρ : Nat → Nat) : ∃ n, WP ρ n p q := by
  induction h generalizing ρ with
  | var => exact ⟨_, .var⟩
  | lam _ ih =>
    obtain ⟨_, h⟩ := ih (push 0 ρ)
    exact ⟨_, .lam h⟩
  | app _ _ ih₁ ih₂ =>
    obtain ⟨_, h₁⟩ := ih₁ ρ
    obtain ⟨_, h₂⟩ := ih₂ ρ
    exact ⟨_, .app h₁ h₂⟩
  | beta _ _ ih₁ ih₂ =>
    obtain ⟨m, h₂⟩ := ih₂ ρ
    obtain ⟨_, h₁⟩ := ih₁ (push m ρ)
    exact ⟨_, .beta h₁ h₂⟩

theorem WP.ren (h : WP ρ n p q) (f : Nat → Nat) (e : ∀ i, ρ i = τ (f i)) :
    WP τ n (p.ren f) (q.ren f) := by
  induction h generalizing τ f with
  | var => rw [e]; exact .var
  | lam _ ih =>
    apply WP.lam
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => exact e i
  | app _ _ ih₁ ih₂ => exact .app (ih₁ _ e) (ih₂ _ e)
  | beta _ _ ih₁ ih₂ =>
    rw [T.ren_inst]
    refine .beta (ih₁ _ ?_) (ih₂ _ e)
    intro i
    cases i with
    | zero => rfl
    | succ i => exact e i

theorem WP.sub (h : WP ρ n p q) {s r : Nat → T}
    (e : ∀ i, WP τ (ρ i) (s i) (r i)) : WP τ n (p.sub s) (q.sub r) := by
  induction h generalizing τ s r with
  | var => exact e _
  | lam _ ih =>
    apply WP.lam
    apply ih
    intro i
    cases i with
    | zero => exact WP.var (i := 0) (ρ := push 0 τ)
    | succ i => exact (e i).ren Nat.succ (fun _ => rfl)
  | app _ _ ih₁ ih₂ => exact .app (ih₁ e) (ih₂ e)
  | beta _ _ ih₁ ih₂ =>
    rw [T.sub_inst]
    refine .beta (ih₁ ?_) (ih₂ e)
    intro i
    cases i with
    | zero => exact WP.var (i := 0) (ρ := push _ τ)
    | succ i => exact (e i).ren Nat.succ (fun _ => rfl)

theorem WP.inst (h : WP (push m ρ) n b b') (g : WP ρ m u u') :
    WP ρ n (b.inst u) (b'.inst u') := by
  apply h.sub (s := ext u T.var) (r := ext u' T.var)
  intro i
  cases i
  · exact g
  · exact .var

end HeadCost

inductive HeadPar : T → T → Prop where
  | var {i} : HeadPar (.var i) (.var i)
  | lam {b b'} : Par b b' → HeadPar (.lam b) (.lam b')
  | app {p p' q q'} : HeadPar p p' → Par q q' → HeadPar (p ⬝ₜ q) (p' ⬝ₜ q')

variable {p q t a b u v : T}

theorem HeadPar.pull (h : HeadPar p q) (e : H q t) : ∃ v, H p v ∧ Par v t := by
  induction h generalizing t with
  | var => cases e
  | lam => cases e
  | app hp hq ih =>
    cases e with
    | root =>
      cases hp with
      | lam h => exact ⟨_, .root, h.inst hq⟩
    | left e =>
      obtain ⟨w, h, g⟩ := ih e
      exact ⟨_, .left h, .app g hq⟩

theorem HeadCost.WP.factor {ρ : Nat → Nat} {n : Nat} (h : WP ρ n p q) :
    ∃ t, Hs p t ∧ HeadPar t q := by
  induction n using Nat.strongRecOn generalizing p q with
  | ind n ih =>
    cases h with
    | var => exact ⟨_, .refl, .var⟩
    | lam h => exact ⟨_, .refl, .lam h.par⟩
    | app h g =>
      obtain ⟨w, hw, hz⟩ := ih _ (by omega) h
      exact ⟨_, hw.left _, .app hz g.par⟩
    | beta h g =>
      obtain ⟨w, hw, hz⟩ := ih _ (by omega) (h.inst g)
      exact ⟨_, .step .root hw, hz⟩

theorem Par.factor (h : Par p q) : ∃ t, Hs p t ∧ HeadPar t q := by
  obtain ⟨n, hn⟩ := HeadCost.existsWP h (fun _ => 0)
  exact hn.factor

theorem Par.pull (h : Par p q) (g : Hs q t) : ∃ v, Hs p v ∧ HeadPar v t := by
  induction g generalizing p with
  | refl => exact h.factor
  | step e _ ih =>
    obtain ⟨_, hs, hp⟩ := h.factor
    obtain ⟨_, he, hv⟩ := hp.pull e
    obtain ⟨_, h₁, h₂⟩ := ih hv
    exact ⟨_, hs.trans (.step he h₁), h₂⟩

inductive HeadRed : T → T → Prop where
  | var {i} : HeadRed (.var i) (.var i)
  | lam {b b'} : Red b b' → HeadRed (.lam b) (.lam b')
  | app {p p' q q'} : HeadRed p p' → Red q q' → HeadRed (p ⬝ₜ q) (p' ⬝ₜ q')

variable {p p' q q' b b' u u' v t a : T} {i n : Nat}

theorem HeadRed.refl (t : T) : HeadRed t t := by
  induction t with
  | var => exact .var
  | lam => exact .lam .refl
  | app _ _ ih _ => exact .app ih .refl

theorem HeadRed.red (h : HeadRed p q) : Red p q := by
  induction h with
  | var => exact .refl
  | lam e => exact e.lam
  | app _ e ih => exact ih.app e

theorem HeadRed.trans (h : HeadRed p q) (g : HeadRed q t) : HeadRed p t := by
  induction h generalizing t with
  | var =>
    cases g
    exact .var
  | lam h =>
    cases g with
    | lam e => exact .lam (h.trans e)
  | app _ h ih =>
    cases g with
    | app e d => exact .app (ih e) (h.trans d)
theorem HeadPar.headRed (h : HeadPar p q) : HeadRed p q := by
  induction h with
  | var => exact .var
  | lam e => exact .lam e.red
  | app _ e ih => exact .app ih e.red

theorem Red.factor (h : Red p q) : ∃ t, Hs p t ∧ HeadRed t q := by
  induction h with
  | refl => exact ⟨_, .refl, .refl _⟩
  | step h _ ih =>
    obtain ⟨_, ha, hb⟩ := ih
    obtain ⟨_, hc, hd⟩ := h.pull ha
    exact ⟨_, hc, hd.headRed.trans hb⟩
theorem Red.head_lam (h : Red t (.lam b)) : ∃ b', Hs t (.lam b') ∧ Red b' b := by
  obtain ⟨w, hw, hh⟩ := h.factor
  cases hh with
  | lam e => exact ⟨_, hw, e⟩
theorem Red.head_var (h : Red t (.var i)) : Hs t (.var i) := by
  obtain ⟨w, hw, hh⟩ := h.factor
  cases hh
  exact hw

/-- Specializing the head reduction on a fresh variable passes an arbitrary
argument to the next stage without inspecting it. -/
theorem Red.head_id (h : Red t (.lam (.var 0))) (u : T) : Hs (t ⬝ₜ u) u := by
  have e : Red (t.ren Nat.succ ⬝ₜ .var 0) (.var 0) :=
    ((h.ren Nat.succ).left _).trans (Red.beta _ _)
  have d := e.head_var.sub (ext u T.var)
  simpa only [T.sub_app, T.sub_ren, T.sub_var, ext_zero, ext_succ, T.sub_id] using d

/-- An invariant giving a next weak-head step rules out a head abstraction. -/
theorem NoHeadLam.of_progress {P : T → Prop} (ht : P t)
    (step : ∀ {a}, P a → ∃ b, H a b ∧ P b) : NoHeadLam t := by
  have propagate : ∀ {r s}, Hs r s → P r → P s := by
    intro r s e
    induction e with
    | refl => exact id
    | step h _ ih =>
      intro hr
      obtain ⟨_, f, hf⟩ := step hr
      exact ih ((f.det h) ▸ hf)
  intro b e
  obtain ⟨_, f, _⟩ := step (propagate e ht)
  cases f

theorem NoHeadLam.of_blocks {r : Nat → T}
    (h : ∀ n, ∃ u, H (r n) u ∧ Hs u (r (n+1))) : NoHeadLam (r 0) := by
  apply NoHeadLam.of_progress (P := fun t => ∃ n, Hs t (r n)) ⟨0, .refl⟩
  rintro t ⟨n,e⟩
  cases e with
  | refl =>
    obtain ⟨u,step,rest⟩ := h n
    exact ⟨u,step,n+1,rest⟩
  | step f e => exact ⟨_,f,n,e⟩

theorem NoHeadLam.of_infinite {r : Nat → T} (h : ∀ n, H (r n) (r (n+1))) :
    NoHeadLam (r 0) :=
  .of_blocks (r := r) fun n => ⟨_,h n,.refl⟩

theorem NoHeadLam.hs (h : NoHeadLam p) (e : Hs p q) : NoHeadLam q :=
  fun _ g => h _ (e.trans g)

theorem NoHeadLam.red (h : NoHeadLam p) (e : Red p q) : NoHeadLam q := by
  intro b g
  obtain ⟨_,f,_⟩ := Red.head_lam (e.trans g.red)
  exact h _ f

/-- A divergent head cannot consume its last argument during β reduction. -/
theorem Red.app_inv (e : Red (p ⬝ₜ q) t) (h : NoHeadLam p) :
    ∃ a b, t = a ⬝ₜ b ∧ Red p a ∧ Red q b := by
  generalize he : p ⬝ₜ q = u at e
  induction e generalizing p q with
  | refl => exact ⟨_,_,he.symm,.refl,.refl⟩
  | step f _ ih =>
    subst_vars
    cases f with
    | beta => exact (h _ .refl).elim
    | app fp fq =>
      obtain ⟨a,b,ht,ha,hb⟩ := ih (h.red fp.red) rfl
      exact ⟨a,b,ht,.step fp ha,.step fq hb⟩

theorem NoHeadLam.left (h : NoHeadLam p) (q : T) : NoHeadLam (p ⬝ₜ q) := by
  intro b e
  obtain ⟨_,_,e',_⟩ := e.red.app_inv h
  cases e'

end Scott
