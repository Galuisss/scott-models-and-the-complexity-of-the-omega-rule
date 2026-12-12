module

public import Scott.SyntaxConfluence

@[expose] public section

/-! Last-argument cancellation for terms with no weak-head abstraction. -/

namespace Scott

variable {p q r s t u v : T}

theorem EtaRed.app_inv (e : EtaRed (p ⬝ₜ q) t) :
    ∃ a b, t = a ⬝ₜ b ∧ EtaRed p a ∧ EtaRed q b := by
  generalize he : p ⬝ₜ q = u at e
  induction e generalizing p q with
  | refl => exact ⟨_,_,he.symm,.refl,.refl⟩
  | step f _ ih =>
    subst_vars
    cases f with
    | app fp fq =>
      obtain ⟨a,b,ht,ha,hb⟩ := ih rfl
      exact ⟨a,b,ht,.step fp ha,.step fq hb⟩

theorem NoHeadLam.betaEtaRed (h : NoHeadLam p) (e : BEtaRed p q) : NoHeadLam q := by
  induction e with
  | refl => exact h
  | step f _ ih =>
    rcases f with d | d
    · exact ih (h.red d)
    · exact ih (h.eta d)

theorem BEtaRed.app_inv (e : BEtaRed (p ⬝ₜ q) t) (h : NoHeadLam p) :
    ∃ a b, t = a ⬝ₜ b ∧ BEtaRed p a ∧ BEtaRed q b := by
  generalize he : p ⬝ₜ q = u at e
  induction e generalizing p q with
  | refl => exact ⟨_,_,he.symm,.refl,.refl⟩
  | step f _ ih =>
    subst_vars
    rcases f with d | d
    · obtain ⟨_,_,rfl,fp,fq⟩ := d.app_inv h
      obtain ⟨a,b,ht,ha,hb⟩ := ih (h.red fp) rfl
      exact ⟨a,b,ht,.step (.inl fp) ha,.step (.inl fq) hb⟩
    · obtain ⟨_,_,rfl,fp,fq⟩ := d.app_inv
      obtain ⟨a,b,ht,ha,hb⟩ := ih (h.eta fp) rfl
      exact ⟨a,b,ht,.step (.inr fp) ha,.step (.inr fq) hb⟩

/-- Both the head and the final argument are invariant up to βη conversion. -/
theorem BEtaEqv.app_inv (e : BEtaEqv (p ⬝ₜ q) (r ⬝ₜ s))
    (hp : NoHeadLam p) (hr : NoHeadLam r) : BEtaEqv p r ∧ BEtaEqv q s := by
  obtain ⟨_,f,g⟩ := e.join
  obtain ⟨_,_,rfl,f₁,f₂⟩ := f.app_inv hp
  obtain ⟨_,_,eq,g₁,g₂⟩ := g.app_inv hr
  cases eq
  exact ⟨.trans f₁.eqv (.symm g₁.eqv), .trans f₂.eqv (.symm g₂.eqv)⟩

theorem NoHeadLam.separate (h : NoHeadLam t) (hne : ¬ BEtaEqv p q) :
    ¬ BEtaEqv (t ⬝ₜ p) (t ⬝ₜ p ⬝ₜ q) :=
  fun e => hne (e.app_inv h (h.left p)).2

private theorem steps_fixed {α : Type} {R : α → α → Prop} {a b : α}
    (h : ∀ {c}, R a c → c = a) (e : Steps R a b) : b = a := by
  induction e with
  | refl => rfl
  | step f _ ih =>
    cases h f
    exact ih h

private theorem normal_fixed (h : ∀ {q}, Par p q → q = p) (g : ∀ {q}, EPar p q → q = p)
    (e : BEtaRed p r) : r = p := by
  apply steps_fixed _ e
  rintro _ (d|d)
  · exact steps_fixed h d
  · exact steps_fixed g d

theorem k_ne_i_betaEta :
    ¬ BEtaEqv (.lam (.lam (.var 1))) (.lam (.var 0)) := by
  intro e
  obtain ⟨_,f,g⟩ := e.join
  have hk := normal_fixed
    (by intro _ d; cases d with | lam d => cases d with | lam d => cases d; rfl)
    (by intro _ d; cases d with | lam d => cases d with | lam d => cases d; rfl) f
  have hi := normal_fixed
    (by intro _ d; cases d with | lam d => cases d; rfl)
    (by intro _ d; cases d with | lam d => cases d; rfl) g
  cases hk.symm.trans hi

theorem NoHeadLam.ne_betaEta (h : NoHeadLam t) :
    ¬ BEtaEqv (t ⬝ₜ .lam (.lam (.var 1))) (t ⬝ₜ .lam (.lam (.var 1)) ⬝ₜ .lam (.var 0)) :=
  h.separate k_ne_i_betaEta

theorem NoHeadLam.ne_beta (h : NoHeadLam t) :
    ¬ BEqv (t ⬝ₜ .lam (.lam (.var 1))) (t ⬝ₜ .lam (.lam (.var 1)) ⬝ₜ .lam (.var 0)) :=
  fun e => h.ne_betaEta e.betaEta

end Scott
