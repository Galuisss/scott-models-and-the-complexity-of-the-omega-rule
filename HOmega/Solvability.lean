import HOmega.Beta
import HOmega.WFExhaust

namespace HOmega

variable {p q r b : T} {l : List T} {n : Nat}

theorem HeadRun.beta_head (h : HeadRun p l) : ∃ t, BetaRed (spine p l) t ∧ HNF t := by
  induction h with
  | atom => exact ⟨_,.refl,0,_,_,.inl rfl,rfl⟩
  | var => exact ⟨_,.refl,0,_,_,.inr ⟨_,rfl⟩,rfl⟩
  | push _ ih => exact ih
  | @pop b q l _ ih =>
    obtain ⟨t,e,f⟩ := ih
    exact ⟨t,(BetaRed.spine (.single .root) l).trans e,f⟩
  | lam _ ih =>
    obtain ⟨_,e,k,u,l,h,rfl⟩ := ih
    exact ⟨_,e.map T.lam Beta.lam,k+1,u,l,h,rfl⟩

private theorem lams_succ (n : Nat) (p : T) : lams (n+1) p = lams n (.lam p) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg T.lam ih

private theorem bind_all (p u : T) (n : Nat) (hp : (lams n p).Closed) :
    BetaRed (spine (lams n p) (List.replicate n u)) (p.sub (fun _ => u)) := by
  induction n generalizing p with
  | zero =>
    change BetaRed p _
    rw [T.Closed.sub (t := p) hp]
    exact .refl
  | succ n ih =>
    rw [lams_succ] at hp ⊢
    rw [List.replicate_succ',spine_append]
    apply (BetaRed.spine (ih (.lam p) hp) [u]).trans
    have e : ((p.sub (up (fun _ => u))).inst u) = p.sub (fun _ => u) := by
      rw [T.inst,T.sub_sub]
      congr 1
      funext i
      cases i with
      | zero => rfl
      | succ i => exact T.inst_ren_succ u u
    rw [← e]
    exact .single .root

private theorem constant_ground (n : Nat) : (lams n Encoding.I).Ground := by
  induction n with
  | zero => exact Encoding.I_ground
  | succ _ ih => exact ⟨ih.closed.scoped 1,ih.pure⟩

private theorem constant_apply (l : List T) :
    BetaRed (spine (lams l.length Encoding.I) l) Encoding.I := by
  induction l with
  | nil => exact .refl
  | cons u l ih =>
    have h : BetaRed (.lam (lams l.length Encoding.I) ⬝ u) (lams l.length Encoding.I) := by
      have e := (constant_ground l.length).closed.inst u
      exact (show BetaRed _ ((lams l.length Encoding.I).inst u) from .single .root) |>.trans
        (by rw [e]; exact .refl)
    exact (h.spine l).trans ih

private theorem pure_head (h : (lams n (spine p l)).Pure) : p.Pure := by
  have e : (spine p l).Pure := by
    induction n with
    | zero => exact h
    | succ _ ih => exact ih h
  clear h
  induction l generalizing p with
  | nil => exact e
  | cons _ _ ih => exact (ih e).1

/-- Apply a copy of the same constant function to each head binder. -/
theorem HNF.test (h : HNF p) (hp : p.Ground) :
    ∃ l, (∀ x ∈ l, x.Ground) ∧ BetaRed (spine p l) Encoding.I := by
  obtain ⟨k,b,l,h,rfl⟩ := h
  rcases h with rfl|⟨i,rfl⟩
  · exact False.elim (pure_head hp.pure)
  let u := lams l.length Encoding.I
  refine ⟨List.replicate k u,?_,?_⟩
  · intro x hx
    rw [List.eq_of_mem_replicate hx]
    exact constant_ground _
  · apply (bind_all _ u k hp.closed).trans
    rw [spine_sub,T.sub_var]
    simpa only [List.length_map] using constant_apply (l.map (·.sub (fun _ => u)))

theorem HNF.sol (h : HNF p) (hp : p.Ground) : Sol p := by
  obtain ⟨l,a,e⟩ := h.test hp
  exact ⟨l,_,a,⟨Encoding.I_ground,Encoding.I_nf⟩,e.red⟩

theorem HeadRun.sol (h : HeadRun p []) (hp : p.Ground) : Sol p := by
  obtain ⟨t,e,g⟩ := h.head
  exact (g.sol (e.ground hp)).back e

theorem sol_iff_head (hp : p.Ground) : Sol p ↔ HeadRun p [] :=
  ⟨Sol.headRun,fun h => h.sol hp⟩

theorem sol_iff_hnf (hp : p.Ground) : Sol p ↔ ∃ t, Red none p t ∧ HNF t := by
  constructor
  · exact fun h => h.headRun.head
  · rintro ⟨t,e,h⟩
    exact (h.sol (e.ground hp)).back e

theorem sol_iff_beta_hnf (hp : p.Ground) : Sol p ↔ ∃ t, BetaRed p t ∧ HNF t := by
  constructor
  · exact fun h => h.headRun.beta_head
  · rintro ⟨t,e,h⟩
    exact (h.sol (e.red.ground hp)).back e.red

theorem sol_iff_test (hp : p.Ground) :
    Sol p ↔ ∃ l, (∀ x ∈ l, x.Ground) ∧ BetaRed (spine p l) Encoding.I := by
  constructor
  · intro h
    obtain ⟨t,e,g⟩ := (sol_iff_beta_hnf hp).mp h
    obtain ⟨l,f,k⟩ := g.test (e.red.ground hp)
    exact ⟨l,f,(e.spine l).trans k⟩
  · rintro ⟨l,f,k⟩
    exact ⟨l,_,f,⟨Encoding.I_ground,Encoding.I_nf⟩,k.red⟩

end HOmega
