module

public import Scott.SyntaxEta

@[expose] public section

/-! Commutation of β and η, and confluence of their union. -/

namespace Scott

variable {p q r s t u v b : T}

theorem Par.sub_fix (h : Par p q) (σ : Nat → T) (e : p.sub σ = p) :
    q.sub σ = q := by
  induction h generalizing σ with
  | var => exact e
  | lam _ ih =>
    rw [T.sub_lam] at e ⊢
    exact congrArg T.lam (ih _ (T.lam.inj e))
  | app _ _ hp hq =>
    rw [T.sub_app] at e ⊢
    rw [hp _ (T.app.inj e).1, hq _ (T.app.inj e).2]
  | beta _ _ hp hq =>
    rw [T.sub_app,T.sub_lam] at e
    rw [T.sub_inst, hp _ (T.lam.inj (T.app.inj e).1), hq _ (T.app.inj e).2]

theorem Par.shift_inv (h : Par (p.ren Nat.succ) q) :
    ∃ t, q = t.ren Nat.succ ∧ Par p t := by
  let σ := fun i => (ext (.var 0) T.var i).ren Nat.succ
  have e (z : T) : z.sub σ = (z.inst (.var 0)).ren Nat.succ :=
    (T.ren_sub _ _ _).symm
  refine ⟨q.inst (.var 0), ?_, ?_⟩
  · rw [← e]
    exact (h.sub_fix σ (by rw [e,T.inst_ren_succ])).symm
  · simpa only [T.inst_ren_succ] using h.inst (Par.refl (.var 0))

theorem T.rebind (b : T) :
    (b.ren (upRen Nat.succ)).inst (.var 0) = b := by
  unfold T.inst
  rw [T.sub_ren]
  have e : (fun i => ext (.var 0) T.var (upRen Nat.succ i)) = T.var := by
    funext i
    cases i <;> rfl
  rw [e,T.sub_id]

/-- A β contraction can overlap the body of an η redex exactly at its root. -/
theorem Par.eta_body (h : Par (p.ren Nat.succ ⬝ₜ .var 0) t) :
    ∃ u, Par p u ∧ EtaRed (.lam t) u := by
  generalize he : p.ren Nat.succ ⬝ₜ .var 0 = q at h
  cases h with
  | var | lam => cases he
  | app f g =>
    cases he
    cases g
    obtain ⟨_,rfl,h⟩ := f.shift_inv
    exact ⟨_,h,.eta _⟩
  | beta f g =>
    cases p with
    | var | app => cases he
    | lam b =>
      cases he
      cases g
      have e := f.inst (Par.refl (.var 0))
      rw [T.rebind] at e
      exact ⟨_,.lam e,.refl⟩

/-- Residuals of an η contraction may be duplicated, but a parallel β step
remains one parallel β step after η contraction. -/
theorem Par.eta_commute (h : Par p q) (e : EPar p u) :
    ∃ v, EtaRed q v ∧ Par u v := by
  induction h generalizing u with
  | var =>
    cases e
    exact ⟨_,.refl,.var⟩
  | app _ _ hp hq =>
    cases e with
    | app f g =>
      obtain ⟨_,e₁,h₁⟩ := hp f
      obtain ⟨_,e₂,h₂⟩ := hq g
      exact ⟨_,e₁.app e₂,.app h₁ h₂⟩
  | lam _ ih =>
    cases e with
    | lam f =>
      obtain ⟨_,e',h'⟩ := ih f
      exact ⟨_,e'.lam,.lam h'⟩
    | eta f =>
      obtain ⟨_,e',h'⟩ := ih (.app (f.ren Nat.succ) .var)
      obtain ⟨v, d, k⟩ := h'.eta_body
      exact ⟨v,e'.lam.trans k,d⟩
  | beta _ _ hp hq =>
    cases e with
    | app f g =>
      obtain ⟨_,e₂,h₂⟩ := hq g
      cases f with
      | lam d =>
        obtain ⟨_,e₁,h₁⟩ := hp d
        exact ⟨_,e₁.inst e₂,.beta h₁ h₂⟩
      | eta d =>
        obtain ⟨_,e₁,h₁⟩ := hp (.app (d.ren Nat.succ) .var)
        refine ⟨_,e₁.inst e₂,?_⟩
        have k := h₁.inst h₂
        simpa only [T.inst,T.sub_app,T.sub_ren,T.sub_var,ext_zero,ext_succ,T.sub_id] using k

theorem Par.eta_strip (h : Par p q) (e : EtaRed p u) :
    ∃ v, EtaRed q v ∧ Par u v := by
  induction e generalizing q with
  | refl => exact ⟨_,.refl,h⟩
  | step f _ ih =>
    obtain ⟨_,e',h'⟩ := h.eta_commute f
    obtain ⟨v,d,k⟩ := ih h'
    exact ⟨v,e'.trans d,k⟩

theorem Red.eta_join (h : Red p q) (e : EtaRed p u) :
    ∃ v, EtaRed q v ∧ Red u v := by
  induction h generalizing u with
  | refl => exact ⟨_,e,.refl⟩
  | step f _ ih =>
    obtain ⟨_,e',h'⟩ := f.eta_strip e
    obtain ⟨v,d,k⟩ := ih e'
    exact ⟨v,d,.step h' k⟩

theorem EtaRed.join (h : EtaRed p q) (e : EtaRed p u) : ∃ v, EtaRed q v ∧ EtaRed u v :=
  Diamond.steps (R := EPar) (fun _ _ _ => EPar.diamond) h e

/-- Each block is a finite sequence of β steps or a finite sequence of η steps. -/
def BEtaBlock (p q : T) : Prop := Red p q ∨ EtaRed p q
abbrev BEtaRed := Steps BEtaBlock

theorem BEtaBlock.diamond : Diamond BEtaBlock := by
  intro a b c h e
  rcases h with h | h <;> rcases e with e | e
  · obtain ⟨_,f,g⟩ := h.join e
    exact ⟨_,.inl f,.inl g⟩
  · obtain ⟨_,f,g⟩ := h.eta_join e
    exact ⟨_,.inr f,.inl g⟩
  · obtain ⟨_,f,g⟩ := e.eta_join h
    exact ⟨_,.inl g,.inr f⟩
  · obtain ⟨_,f,g⟩ := h.join e
    exact ⟨_,.inr f,.inr g⟩

theorem BEtaRed.join (h : BEtaRed p q) (e : BEtaRed p u) :
    ∃ v, BEtaRed q v ∧ BEtaRed u v :=
  BEtaBlock.diamond.steps h e

theorem BEtaRed.lam (h : BEtaRed p q) : BEtaRed (.lam p) (.lam q) := by
  refine h.map T.lam ?_
  rintro _ _ (e|e)
  · exact .inl e.lam
  · exact .inr e.lam

theorem BEtaRed.app (h : BEtaRed p q) (e : BEtaRed u v) :
    BEtaRed (p ⬝ₜ u) (q ⬝ₜ v) := by
  apply Steps.trans (b := q ⬝ₜ u)
  · refine h.map (· ⬝ₜ u) ?_
    rintro _ _ (d|d)
    · exact .inl (d.left _)
    · exact .inr (d.app .refl)
  · refine e.map (q ⬝ₜ ·) ?_
    rintro _ _ (d|d)
    · exact .inl (d.right _)
    · exact .inr (EtaRed.app .refl d)

theorem BEtaEqv.join (e : BEtaEqv p q) :
    ∃ v, BEtaRed p v ∧ BEtaRed q v := by
  induction e with
  | refl => exact ⟨_,.refl,.refl⟩
  | symm _ ih =>
    obtain ⟨_,a,b⟩ := ih
    exact ⟨_,b,a⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨_,a,b⟩ := ih₁
    obtain ⟨_,c,d⟩ := ih₂
    obtain ⟨_,f,g⟩ := b.join c
    exact ⟨_,a.trans f,d.trans g⟩
  | lam _ ih =>
    obtain ⟨_,a,b⟩ := ih
    exact ⟨_,a.lam,b.lam⟩
  | app _ _ ih₁ ih₂ =>
    obtain ⟨_,a,b⟩ := ih₁
    obtain ⟨_,c,d⟩ := ih₂
    exact ⟨_,a.app c,b.app d⟩
  | beta => exact ⟨_,.single (.inl (Red.beta _ _)),.refl⟩
  | eta => exact ⟨_,.single (.inr (EtaRed.eta _)),.refl⟩

theorem BEtaEqv.betaCongruence : BetaCongruence BEtaEqv where
  equiv := ⟨fun _ => .refl, BEtaEqv.symm, BEtaEqv.trans⟩
  lam := BEtaEqv.lam
  app := BEtaEqv.app
  beta _ _ := .beta

theorem Par.betaEta (h : Par p q) : BEtaEqv p q := BEtaEqv.betaCongruence.par h

theorem Red.betaEta (h : Red p q) : BEtaEqv p q := BEtaEqv.betaCongruence.red h

theorem BEqv.betaEta (h : BEqv p q) : BEtaEqv p q :=
  beta_iff_congruent.mp h _ BEtaEqv.betaCongruence

theorem EPar.betaEta (h : EPar p q) : BEtaEqv p q := by
  induction h with
  | var => exact .refl
  | lam _ ih => exact .lam ih
  | app _ _ hp hq => exact .app hp hq
  | eta _ ih => exact .trans .eta ih

theorem EtaRed.betaEta (h : EtaRed p q) : BEtaEqv p q := by
  induction h with
  | refl => exact .refl
  | step f _ ih => exact .trans f.betaEta ih

theorem BEtaRed.eqv (h : BEtaRed p q) : BEtaEqv p q := by
  induction h with
  | refl => exact .refl
  | step f _ ih =>
    rcases f with d | d
    · exact .trans d.betaEta ih
    · exact .trans d.betaEta ih

theorem betaEta_iff_join : BEtaEqv p q ↔ ∃ v, BEtaRed p v ∧ BEtaRed q v := by
  refine ⟨BEtaEqv.join, ?_⟩
  rintro ⟨_,f,g⟩
  exact .trans f.eqv (.symm g.eqv)

end Scott
