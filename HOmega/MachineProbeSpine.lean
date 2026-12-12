import HOmega.MachineProbeBase

namespace HOmega.Probe
open T Run

variable {p q r x y b u v : T} {i j k n : Nat} {l s : List T}

theorem snoc_ind {P : List T → Prop} (l : List T) (nil : P [])
    (snoc : ∀ l a, P l → P (l ++ [a])) : P l := by
  rw [← List.reverse_reverse l]
  generalize l.reverse = k
  induction k with
  | nil => exact nil
  | cons a k ih => rw [List.reverse_cons]; exact snoc _ _ ih

theorem snoc_cases (l : List T) : l = [] ∨ ∃ k a, l = k ++ [a] :=
  snoc_ind (P := fun l => l = [] ∨ ∃ k a, l = k ++ [a]) l (.inl rfl)
    (fun k a _ => .inr ⟨k,a,rfl⟩)

inductive Head (i : Nat) : T → Prop where
  | var : Head i (.var i)
  | app {p q : T} : Head i p → Head i (p ⬝ q)

theorem Head.spine (i : Nat) (l : List T) : Head i (spine (.var i) l) := by
  induction l using snoc_ind with
  | nil => exact .var
  | snoc l a ih => rw [spine_append]; exact .app ih

theorem Head.not_lam (h : Head i p) (b : T) : p ≠ .lam b := by
  rintro rfl
  cases h

theorem Head.not_shift (h : Head 0 (p.ren Nat.succ)) : False := by
  induction p with
  | atom | var | lam =>
    simp only [T.ren_var, T.ren_atom, T.ren_lam] at h
    cases h
  | app p q ih _ =>
    rw [T.ren_app] at h
    cases h with
    | app hp => exact ih hp

theorem Head.one (h : Head i p) (e : One none p q) : Head i q := by
  induction h generalizing q with
  | var => cases e
  | app h ih =>
    cases e with
    | beta => cases h
    | left a => exact .app (ih a)
    | right => exact .app h

theorem Head.red (h : Head i p) (e : Red none p q) : Head i q := by
  induction e with
  | refl => exact h
  | step a _ ih => exact ih (h.one a)

theorem Head.split (h : Head i p) (e : Red none (p ⬝ q) r) :
    ∃ u v, r = u ⬝ v ∧ Red none p u ∧ Red none q v := by
  generalize a : p ⬝ q = y at e
  induction e generalizing p q with
  | refl => exact ⟨_,_,a.symm,.refl,.refl⟩
  | step z e ih =>
    subst_vars
    cases z with
    | beta => cases h
    | left f =>
      obtain ⟨_,_,rfl,b,c⟩ := ih (h.one f) rfl
      exact ⟨_,_,rfl,.step f b,c⟩
    | right f =>
      obtain ⟨_,_,rfl,b,c⟩ := ih h rfl
      exact ⟨_,_,rfl,b,.step f c⟩

theorem Agree.app_inv (e : Agree (p ⬝ q) (x ⬝ y)) (a : Head i p) (b : Head j x) :
    Agree p x ∧ Agree q y := by
  obtain ⟨z,m,r,s⟩ := e
  obtain ⟨u,v,rfl,h,k⟩ := a.split r
  obtain ⟨u',v',g,h',k'⟩ := b.split s
  obtain ⟨rfl,rfl⟩ := T.app.inj g
  exact ⟨⟨u,fun _ e => m _ (.left e),h,h'⟩,⟨v,fun _ e => m _ (.right e),k,k'⟩⟩

theorem agree_var_cast (h : Agree p (.var i)) : Red none p (.var i) :=
  h.of_normal (by intro _ e; cases e)

theorem agree_var_app (h : Head i p) (e : Agree (p ⬝ q) (.var j)) : False := by
  obtain ⟨_,_,eq,_⟩ := h.split (agree_var_cast e)
  contradiction

theorem args_snoc {R : T → T → Prop} (h : Args R l s) (e : R x y) :
    Args R (l ++ [x]) (s ++ [y]) := by
  induction h with
  | nil => exact .cons e .nil
  | cons a _ ih => exact .cons a ih

theorem args_length {R : T → T → Prop} (h : Args R l s) : l.length = s.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem args_unsnoc {R : T → T → Prop} (h : Args R (l ++ [x]) (s ++ [y])) :
    Args R l s := by
  induction l generalizing s with
  | nil =>
    cases s with
    | nil => exact .nil
    | cons a s =>
      cases h with
      | cons _ h =>
        have k := args_length h
        simp at k
  | cons a l ih =>
    cases s with
    | nil =>
      cases h with
      | cons _ h =>
        have k := args_length h
        simp at k
    | cons r s =>
      cases h with
      | cons e h => exact .cons e (ih h)

theorem Agree.spine_var (e : Agree (spine (.var i) l) (spine (.var j) s)) :
    i = j ∧ Args Agree l s := by
  induction l using snoc_ind generalizing s with
  | nil =>
    rcases snoc_cases s with rfl | ⟨s,a,rfl⟩
    · cases agree_var_cast e with
      | refl => exact ⟨rfl,.nil⟩
      | step h _ => cases h
    · rw [spine_append] at e
      exact False.elim (agree_var_app (Head.spine j s) e.symm)
  | snoc l a ih =>
    rw [spine_append] at e
    rcases snoc_cases s with rfl | ⟨s,b,rfl⟩
    · exact False.elim (agree_var_app (Head.spine i l) e)
    · rw [spine_append] at e
      obtain ⟨f,g⟩ := e.app_inv (Head.spine i l) (Head.spine j s)
      obtain ⟨k,h⟩ := ih f
      exact ⟨k,args_snoc h g⟩

/-- A header with innermost head variable zero cannot disappear by η. -/
inductive Header : Nat → T → Prop where
  | zero {p : T} : Head 0 p → Header 0 p
  | lam {n : Nat} {b : T} : Header n b → Header (n+1) (.lam b)

theorem Header.one (h : Header n p) (e : One none p q) : Header n q := by
  induction h generalizing q with
  | zero h => exact .zero (h.one e)
  | lam h ih =>
    cases e with
    | lam f => exact .lam (ih f)
    | eta =>
      cases h with
      | zero h => cases h with | app h => exact False.elim h.not_shift

theorem Header.red (h : Header n p) (e : Red none p q) : Header n q := by
  induction e with
  | refl => exact h
  | step a _ ih => exact ih (h.one a)

theorem Header.incompatible (hp : Header (n+1) p) (hq : Head i q) (e : Agree p q) : False := by
  obtain ⟨z,_,u,v⟩ := e
  cases hp.red u with
  | lam => cases hq.red v

theorem red_var_spine (h : Red none (spine (.var i) l) (.var j)) :
    i = j ∧ l = [] := by
  rcases snoc_cases l with rfl | ⟨l,a,rfl⟩
  · cases h with
    | refl => exact ⟨rfl,rfl⟩
    | step e _ => cases e
  · rw [spine_append] at h
    obtain ⟨_,_,eq,_⟩ := (Head.spine i l).split h
    contradiction

end HOmega.Probe
