import HOmega.MachineProbeVariable

namespace HOmega.Probe
open T Run

variable {p q r x y b u v : T} {i j k n m : Nat} {l s : List T}

def Tip (p : T) := p = .atom ∨ ∃ i, p = .var i

theorem Tip.ren (h : Tip p) (f : Nat → Nat) : Tip (p.ren f) := by
  rcases h with rfl | ⟨_,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_,rfl⟩

theorem Tip.noLam (h : Tip p) (l : List T) (b : T) : spine p l ≠ .lam b := by
  rcases snoc_cases l with rfl | ⟨l,a,rfl⟩
  · rcases h with rfl | ⟨_,rfl⟩ <;> nofun
  · rw [spine_append]
    nofun

theorem neutral_view (h : BNF p) (a : ∀ b, p ≠ .lam b) :
    ∃ q l, Tip q ∧ p = spine q l := by
  induction p with
  | atom => exact ⟨_,[],.inl rfl,rfl⟩
  | var => exact ⟨_,[],.inr ⟨_,rfl⟩,rfl⟩
  | lam b => exact (a b rfl).elim
  | app x y ih _ =>
    obtain ⟨q,l,hq,rfl⟩ := ih h.1 h.2.2
    exact ⟨q,l ++ [y],hq,by rw [spine_append]; rfl⟩

theorem spine_children (h : BNF (spine p l)) :
    l.length ≤ size (spine p l) ∧ ∀ t ∈ l, BNF t ∧ size t < size (spine p l) := by
  induction l using snoc_ind with
  | nil => exact ⟨Nat.zero_le _,by simp⟩
  | snoc l a ih =>
    rw [spine_append] at h ⊢
    simp only [spine, size, List.length_append, List.length_cons, List.length_nil] at h ⊢
    obtain ⟨u,v⟩ := ih h.1
    refine ⟨by omega, ?_⟩
    rw [List.forall_mem_append]
    constructor
    · intro x hx
      obtain ⟨b,r⟩ := v _ hx
      exact ⟨b,by omega⟩
    · intro x hx
      rw [List.mem_singleton.mp hx]
      exact ⟨h.2.1,by omega⟩

theorem normal_filled_neutral (h : Tip p) (e : l.length ≤ n)
    (a : ∀ t ∈ l, Normal (t.fill (tuple n))) : Normal ((spine p l).fill (tuple n)) := by
  rw [spine_fill]
  have b : ∀ t ∈ l.map (·.fill (tuple n)), Normal t := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    exact a x hx
  rcases h with rfl | ⟨i,rfl⟩
  · exact (normal_box b _).back (tuple_apply (by simpa using e))
  · exact normal_spine b i

theorem finite_sample (h : BNF p) (a : size p ≤ n) : Normal (p.fill (tuple n)) := by
  induction p using (measure size).wf.induction with
  | h p ih =>
    by_cases z : ∀ b, p ≠ .lam b
    · obtain ⟨q,l,hq,rfl⟩ := neutral_view h z
      obtain ⟨k,t⟩ := spine_children h
      apply normal_filled_neutral hq (Nat.le_trans k a)
      intro x hx
      obtain ⟨b,r⟩ := t _ hx
      exact ih x r b (Nat.le_trans (Nat.le_of_lt r) a)
    · obtain ⟨b,hb⟩ := Classical.not_forall.mp z
      have e := Classical.byContradiction hb
      subst p
      exact (ih b (Nat.lt_succ_self _) h (Nat.le_of_succ_le a)).lam

theorem monitor_args (h : ∃ N, ∀ n, N ≤ n →
    Args Agree (l.map (·.fill (tuple n))) (s.map (·.fill (tuple n)))) :
    Args Monitor l s := by
  obtain ⟨N,h⟩ := h
  have eq := args_length (h N (Nat.le_refl _))
  simp only [List.length_map] at eq
  induction l generalizing s with
  | nil =>
    cases s with
    | nil => exact .nil
    | cons => contradiction
  | cons a l ih =>
    cases s with
    | nil => contradiction
    | cons b s =>
      apply Args.cons
      · refine ⟨N,fun n hn => ?_⟩
        specialize h n hn
        rw [List.map_cons,List.map_cons] at h
        cases h with
        | cons e _ => exact e
      · refine ih ?_ (Nat.succ.inj eq)
        intro n hn
        specialize h n hn
        rw [List.map_cons,List.map_cons] at h
        cases h with
        | cons _ e => exact e

/-- At sufficiently high arity, both kinds of head have rigid, disjoint shapes. -/
theorem Monitor.spines (h : Monitor (spine p l) (spine q s)) (hp : Tip p) (hq : Tip q) :
    p = q ∧ Args Monitor l s := by
  rcases hp with rfl | ⟨i,rfl⟩ <;> rcases hq with rfl | ⟨j,rfl⟩
  · refine ⟨rfl,monitor_args ?_⟩
    obtain ⟨N,r⟩ := h
    refine ⟨max N (max l.length s.length),fun n hn => ?_⟩
    have e := r n (by omega)
    rw [spine_fill,spine_fill,fill_atom] at e
    exact (e.move (tuple_apply (by simp; omega)) (tuple_apply (by simp; omega))).box_inv.2
  · exact (h.atom_var (Head.spine _ _)).elim
  · have g : Monitor (spine .atom s) (spine (.var i) l) := by
      obtain ⟨N,r⟩ := h
      exact ⟨N,fun n hn => (r n hn).symm⟩
    exact (g.atom_var (Head.spine _ _)).elim
  · obtain ⟨N,r⟩ := h
    have info (n : Nat) (hn : N ≤ n) := by
      have e := r n hn
      rw [spine_fill,spine_fill,fill_var,fill_var] at e
      exact e.spine_var
    exact ⟨congrArg T.var (info N (Nat.le_refl _)).1,
      monitor_args ⟨N,fun n hn => (info n hn).2⟩⟩

def Small (n : Nat) (p : T) : Prop := BNF p ∧ (size p < n ∨ ∃ i, p = .var i)

theorem neutral_peel (hp : Tip p) (hn : BNF (spine p l))
    (hl : ∀ u ∈ l, Small n u) (k : Nat) :
    ∃ q s, Tip q ∧ peel k (spine p l) = spine q s ∧ BNF (spine q s) ∧
      ∀ u ∈ s, Small n u := by
  induction k generalizing p l with
  | zero => exact ⟨p,l,hp,rfl,hn,hl⟩
  | succ k ih =>
    have r : fresh (spine p l) = spine (p.ren Nat.succ) (grow l) := by
      rw [fresh,spine_ren,grow,spine_append]; rfl
    rw [peel,r]
    apply ih (hp.ren _)
    · rw [← r]
      have a := (hp.ren Nat.succ).noLam (rise l)
      rw [rise,← spine_ren] at a
      exact ⟨bnf_ren hn _,trivial,a⟩
    · rw [grow,List.forall_mem_append]
      constructor
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        obtain ⟨a,g⟩ := hl _ hy
        refine ⟨bnf_ren a _,?_⟩
        rcases g with z | ⟨i,rfl⟩
        · exact .inl (by simpa using z)
        · exact .inr ⟨_,rfl⟩
      · intro x hx
        rw [List.mem_singleton.mp hx]
        exact ⟨trivial,.inr ⟨_,rfl⟩⟩

theorem Agree.lam (h : Agree p q) : Agree (.lam p) (.lam q) := by
  obtain ⟨z,hz,u,v⟩ := h
  obtain ⟨x,a,b⟩ := (bnf_normal hz.bnf).lam
  exact ⟨x,a,u.lam.trans b,v.lam.trans b⟩

theorem Agree.lams (h : Agree p q) (n : Nat) : Agree (lams n p) (lams n q) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih.lam

theorem agree_spine (e : Args Agree l s) (h : Normal (spine q s)) : Agree (spine q l) (spine q s) := by
  suffices ∀ {u v r : T}, Red none u r → Red none v r → Normal (spine v s) →
      Agree (spine u l) (spine v s) from this (.refl (a := q)) .refl h
  clear h
  induction e with
  | nil =>
    intro u v r a b g
    obtain ⟨x,n,z⟩ := g
    exact ⟨x,n,a.trans (b.to_normal z n),z⟩
  | cons k _ ih =>
    intro u v r a b g
    obtain ⟨x,_,ha,hb⟩ := k
    exact ih (a.app ha) (b.app hb) g

theorem reflect_neutral (h : Monitor p (spine q s)) (hq : Tip q)
    (hn : BNF (spine q s)) (hs : ∀ u ∈ s, Small n u)
    (ih : ∀ u, size u < n → BNF u → ∀ v, Monitor v u → Agree v u) :
    Agree p (spine q s) := by
  obtain ⟨_,a,k,b,l,hb,rfl⟩ := h.head
  obtain ⟨v,w,hv,r,hv',hw⟩ := neutral_peel hq hn hs k
  have m := (h.move a .refl).peel
  rw [r] at m
  obtain ⟨rfl,z⟩ := m.spines hb hv
  have f : Args Agree l w := by
    clear m r hv' a
    induction z with
    | nil => exact .nil
    | cons g _ rec =>
      rw [List.forall_mem_cons] at hw
      refine .cons ?_ (rec hw.2)
      obtain ⟨n',small⟩ := hw.1
      rcases small with lt | ⟨j,rfl⟩
      · exact ih _ lt n' _ g
      · exact ⟨_,nf_var _,g.var,.refl⟩
  have k0 := (agree_spine f (bnf_normal hv')).lams k
  exact (k0.move .refl ((show Red none (HOmega.lams k (spine b w)) _ from
    by rw [← r]; exact lams_peel _ _))).back a .refl

theorem Monitor.reflect (h : Monitor p q) (hn : BNF q) : Agree p q := by
  induction q using (measure size).wf.induction generalizing p with
  | h q ih =>
    by_cases c : ∀ b, q ≠ .lam b
    · obtain ⟨a,l,ha,rfl⟩ := neutral_view hn c
      apply reflect_neutral (n := size (spine a l)) h ha hn
      · intro x hx
        obtain ⟨b,g⟩ := (spine_children hn).2 x hx
        exact ⟨b,.inl g⟩
      · intro u hlt hu v hv
        exact ih u hlt hv hu
    · obtain ⟨b,hb⟩ := Classical.not_forall.mp c
      have e := Classical.byContradiction hb
      subst q
      have a := ih b (Nat.lt_succ_self _) h.fresh hn
      exact a.lam.move (.single .eta) .refl

end HOmega.Probe
