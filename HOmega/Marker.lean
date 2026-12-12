import HOmega.Common

namespace HOmega

variable {a b p q w x y : T}

/-- Replacing an atom by a closed term reflects freshness for the other variables. -/
private theorem ren_eq_of_fill {f : Nat → Nat}
    (e : (x.ren f).fill a = x.fill a) : x.ren f = x := by
  induction x generalizing f with
  | atom => rfl
  | var => exact e
  | lam _ ih => exact congrArg T.lam (ih (T.lam.inj e))
  | app _ _ ih₁ ih₂ =>
    obtain ⟨h,k⟩ := T.app.inj e
    rw [T.ren_app, ih₁ h, ih₂ k]

theorem T.pull_shift (ha : a.Closed) (e : x.fill a = p.ren Nat.succ) :
    ∃ r : T, x = r.ren Nat.succ ∧ r.fill a = p := by
  have eh : (x.ren Nat.pred).fill a = p := by
    rw [T.fill_ren _ _ ha, e, T.ren_ren]
    exact T.ren_id _
  refine ⟨_, ?_, eh⟩
  apply Eq.symm
  rw [T.ren_ren]
  apply ren_eq_of_fill (a := a)
  rw [← T.ren_ren, T.fill_ren _ _ ha, eh, e]

private theorem pull_eta (hw : w.Ground) (hwlam : ∃ body, w = .lam body)
    (e : x.fill (w ⬝ w) = p.ren Nat.succ ⬝ .var 0) :
    ∃ r : T, x = r.ren Nat.succ ⬝ .var 0 ∧ r.fill (w ⬝ w) = p := by
  cases x with
  | atom =>
    obtain ⟨u,rfl⟩ := hwlam
    cases (T.app.inj e).2
  | var | lam => contradiction
  | app l r =>
    obtain ⟨h,k⟩ := T.app.inj e
    obtain ⟨r',hl,hr⟩ := T.pull_shift (hw.1.app hw.1) h
    have eq : r = .var 0 := by
      cases r with
      | var => exact k
      | atom | lam | app => contradiction
    exact ⟨r',congr (congrArg T.app hl) eq,hr⟩

private theorem pull_lambda (e : x.fill (w ⬝ w) = .lam b) :
    ∃ u, x = .lam u ∧ u.fill (w ⬝ w) = b := by
  cases x with
  | lam u => exact ⟨u,rfl,T.lam.inj e⟩
  | atom | var | app => contradiction

private theorem One.at_lam (h : One none (.lam x) y) :
    (∃ z, One none x z ∧ y = .lam z) ∨ x = y.ren Nat.succ ⬝ .var 0 := by
  cases h with
  | lam e => exact .inl ⟨_,e,rfl⟩
  | eta => exact .inr rfl

private theorem One.at_app (h : One none (p ⬝ q) y) :
    (∃ r, One none p r ∧ y = r ⬝ q) ∨
    (∃ r, One none q r ∧ y = p ⬝ r) ∨
    (∃ u, p = .lam u ∧ y = u.inst q) := by
  cases h with
  | left e => exact .inl ⟨_,e,rfl⟩
  | right e => exact .inr (.inl ⟨_,e,rfl⟩)
  | beta => exact .inr (.inr ⟨_,rfl,rfl⟩)

private theorem unique_root (hn : NF w) (h : One none (w ⬝ w) x)
    (k : One none (w ⬝ w) y) : x = y := by
  rcases h.at_app with ⟨_,r,_⟩ | ⟨_,r,_⟩ | ⟨u,e,rfl⟩
  · exact False.elim (hn _ r)
  · exact False.elim (hn _ r)
  rcases k.at_app with ⟨_,r,_⟩ | ⟨_,r,_⟩ | ⟨v,f,rfl⟩
  · exact False.elim (hn _ r)
  · exact False.elim (hn _ r)
  cases T.lam.inj (e.symm.trans f)
  rfl

/-- Marking w w commutes with one step. Its only internal contraction is δ. -/
theorem One.mark (h : One none (x.fill (w ⬝ w)) y)
    (hw : w.Ground) (hn : NF w) (hwlam : ∃ u, w = .lam u)
    (hr : One none (w ⬝ w) (b.fill (w ⬝ w))) :
    ∃ z, One (some b) x z ∧ z.fill (w ⬝ w) = y := by
  induction x generalizing y with
  | atom => exact ⟨b, .delta rfl, unique_root hn hr h⟩
  | var =>
    rw [T.fill_var] at h
    cases h
  | lam body ih =>
    rw [T.fill_lam] at h
    rcases h.at_lam with ⟨u,e,rfl⟩ | e
    · obtain ⟨z,g,f⟩ := ih e
      exact ⟨_,.lam g,congrArg T.lam f⟩
    · obtain ⟨r,rfl,g⟩ := pull_eta hw hwlam e
      exact ⟨_,.eta,g⟩
  | app l r ih₁ ih₂ =>
    rw [T.fill_app] at h
    rcases h.at_app with ⟨u,e,rfl⟩ | ⟨u,e,rfl⟩ | ⟨u,e,rfl⟩
    · obtain ⟨z,g,f⟩ := ih₁ e
      exact ⟨_,.left g,congrArg (· ⬝ _) f⟩
    · obtain ⟨z,g,f⟩ := ih₂ e
      exact ⟨_,.right g,congrArg (_ ⬝ ·) f⟩
    · obtain ⟨v,rfl,rfl⟩ := pull_lambda e
      exact ⟨_,.beta,T.fill_inst _ _ (hw.1.app hw.1)⟩

theorem Red.mark (h : Red none (x.fill (w ⬝ w)) y)
    (hw : w.Ground) (hn : NF w) (hwlam : ∃ u, w = .lam u)
    (hr : One none (w ⬝ w) (b.fill (w ⬝ w))) :
    ∃ z, Red (some b) x z ∧ z.fill (w ⬝ w) = y := by
  generalize e : x.fill (w ⬝ w) = t at h
  induction h generalizing x with
  | refl => exact ⟨_,.refl,e⟩
  | step k _ ih =>
    rw [← e] at k
    obtain ⟨z,f,g⟩ := k.mark hw hn hwlam hr
    obtain ⟨u,k',g'⟩ := ih g
    exact ⟨u,.step f k',g'⟩

private def Avoid (w p : T) := ∀ x : T, x.fill (w ⬝ w) = p → x.Pure

private theorem Avoid.nf (hwlam : ∃ u, w = .lam u) (hp : NF p) : Avoid w p := by
  intro x e
  subst p
  induction x with
  | atom =>
    obtain ⟨u,rfl⟩ := hwlam
    exact False.elim (hp _ .beta)
  | var => trivial
  | lam _ ih => exact ih (fun _ r => hp _ (.lam r))
  | app _ _ ih₁ ih₂ =>
    exact ⟨ih₁ (fun _ r => hp _ (.left r)), ih₂ (fun _ r => hp _ (.right r))⟩

private theorem Avoid.app (hp : Avoid w p) (hq : Avoid w q) (e : w ≠ p) :
    Avoid w (p ⬝ q) := by
  intro x h
  cases x with
  | atom => exact False.elim (e (T.app.inj h).1)
  | lam | var => contradiction
  | app _ _ => exact ⟨hp _ (T.app.inj h).1,hq _ (T.app.inj h).2⟩

private theorem Avoid.spine (hwlam : ∃ u, w = .lam u) (hp : Avoid w (p ⬝ q))
    {l : List T} (hl : ∀ u ∈ l, NF u) : Avoid w (spine (p ⬝ q) l) := by
  induction l generalizing p q with
  | nil => exact hp
  | cons u l ih =>
    rw [List.forall_mem_cons] at hl
    have e : w ≠ p ⬝ q := by obtain ⟨b,rfl⟩ := hwlam; nofun
    exact ih (hp.app (Avoid.nf hwlam hl.1) e) hl.2

/-- The target has at most one redex, v v. A distinct w w cannot occur. -/
theorem unmark_target {w v x : T} {l : List T}
    (_hw : w.Ground) (_hn : NF w) (hwlam : ∃ b, w = .lam b)
    (hv : NF v) (hne : w ≠ v) (hl : ∀ p ∈ l, NF p)
    (he : x.fill (w ⬝ w) = spine (v ⬝ v) l) : x.Pure := by
  have a := Avoid.nf hwlam hv
  exact Avoid.spine hwlam (a.app a hne) hl x he

theorem unmark_nf (hwlam : ∃ b, w = .lam b) (h : NF (x.fill (w ⬝ w))) : x.Pure :=
  Avoid.nf hwlam h x rfl

end HOmega
