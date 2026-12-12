import HOmega.MachineProbeSpine

namespace HOmega.Probe
open T Run

variable {p q r x y b u v : T} {i j k n : Nat} {l s : List T}

/-- The list of actual arguments under one additional binder. -/
def rise (l : List T) := l.map (·.ren Nat.succ)
def grow (l : List T) := rise l ++ [.var 0]

/-- The closed probe at arity n is box n [], i.e. λx₁…xₙz.z x₁…xₙ. -/
def box : Nat → List T → T
  | 0, l => .lam (spine (.var 0) (rise l))
  | k+1, l => .lam (box k (grow l))

def tuple (n : Nat) := box n []

theorem box_header (k : Nat) (l : List T) : Header (k+1) (box k l) := by
  induction k generalizing l with
  | zero => exact .lam (.zero (.spine _ _))
  | succ k ih => exact .lam (ih _)

theorem box_sub (k : Nat) (l : List T) (s : Nat → T) :
    (box k l).sub s = box k (l.map (·.sub s)) := by
  induction k generalizing l s with
  | zero =>
    simp only [box, sub_lam, spine_sub, sub_var, up_zero, rise,
      List.map_map, Function.comp_def, sub_ren, ren_sub, up_succ]
  | succ k ih =>
    simp only [box, sub_lam, ih, grow, rise, List.map_append, List.map_map, Function.comp_def,
      sub_ren, ren_sub, up_succ, List.map_cons, sub_var, up_zero, List.map_nil]

theorem box_step (k : Nat) (l : List T) (p : T) :
    Red none (box (k+1) l ⬝ p) (box k (l ++ [p])) := by
  apply Red.beta.trans
  change Red none ((box k (grow l)).inst p) _
  rw [inst, box_sub]
  have he : (grow l).map (·.sub (ext p var)) = l ++ [p] := by
    have h : (fun x : T => (x.ren Nat.succ).sub (ext p var)) = id := by
      funext x
      exact inst_ren_succ x p
    simp only [grow, rise, List.map_append, List.map_map, Function.comp_def, h,
      List.map_id, List.map_cons, sub_var, ext_zero, List.map_nil]
  rw [he]
  exact .refl

theorem tuple_apply (h : l.length ≤ n) :
    Red none (spine (tuple n) l) (box (n-l.length) l) := by
  induction l using snoc_ind with
  | nil => exact .refl
  | snoc l a ih =>
    simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
    rw [spine_append]
    apply ((ih (by omega)).left a).trans
    rw [show n-l.length = n-(l.length+1)+1 by omega]
    exact box_step _ _ _

theorem rise_scoped (h : ∀ t ∈ l, t.Scoped i) : ∀ t ∈ rise l, t.Scoped (i+1) := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
  exact (h _ hx).ren (fun _ e => Nat.succ_lt_succ e)

theorem rise_pure (h : ∀ t ∈ l, t.Pure) : ∀ t ∈ rise l, t.Pure := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
  exact (h _ hx).ren _

theorem box_scoped (h : ∀ t ∈ l, t.Scoped i) (n : Nat) : (box n l).Scoped i := by
  induction n generalizing i l with
  | zero =>
    suffices ∀ u : List T, (∀ t ∈ u, t.Scoped (i+1)) → (spine (.var 0) u).Scoped (i+1) from
      this _ (rise_scoped h)
    intro u
    induction u using snoc_ind with
    | nil => exact fun _ => Nat.zero_lt_succ _
    | snoc u a ih =>
      rw [spine_append, List.forall_mem_append]
      exact fun g => ⟨ih g.1, g.2 _ (by simp)⟩
  | succ n ih =>
    apply ih (l := grow l) (i := i+1)
    rw [grow, List.forall_mem_append]
    exact ⟨rise_scoped h, by simpa only [List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true] using (show (var 0).Scoped (i+1) from Nat.zero_lt_succ _)⟩

theorem box_pure (h : ∀ t ∈ l, t.Pure) (n : Nat) : (box n l).Pure := by
  induction n generalizing l with
  | zero =>
    suffices ∀ u : List T, (∀ t ∈ u, t.Pure) → (spine (.var 0) u).Pure from
      this _ (rise_pure h)
    intro u
    induction u using snoc_ind with
    | nil => exact fun _ => trivial
    | snoc u a ih =>
      rw [spine_append, List.forall_mem_append]
      exact fun g => ⟨ih g.1, g.2 _ (by simp)⟩
  | succ n ih =>
    apply ih (l := grow l)
    rw [grow, List.forall_mem_append]
    exact ⟨rise_pure h,by simp [T.Pure]⟩

theorem tuple_ground (n : Nat) : (tuple n).Ground :=
  ⟨box_scoped (i := 0) (l := []) (by simp) _, box_pure (l := []) (by simp) _⟩

theorem Normal.lam (h : Normal p) : Normal (.lam p) := by
  obtain ⟨u,n,a⟩ := h
  exact (bnf_normal (p := .lam u) n.bnf).back a.lam

theorem normal_rise (h : ∀ t ∈ l, Normal t) : ∀ t ∈ rise l, Normal t := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
  exact (h _ hx).ren _

theorem normal_var (i : Nat) : Normal (.var i) := bnf_normal trivial

theorem normal_spine (h : ∀ t ∈ l, Normal t) (i : Nat) : Normal (spine (.var i) l) := by
  induction l using snoc_ind with
  | nil => exact normal_var i
  | snoc l a ih =>
    rw [spine_append]
    rw [List.forall_mem_append] at h
    obtain ⟨p,m,e⟩ := ih h.1
    obtain ⟨q,n,r⟩ := h.2 a (by simp)
    exact (bnf_normal (p := p ⬝ q)
      ⟨m.bnf,n.bnf,((Head.spine i l).red e).not_lam⟩).back (e.app r)

theorem normal_box (h : ∀ t ∈ l, Normal t) (n : Nat) : Normal (box n l) := by
  induction n generalizing l with
  | zero => exact (normal_spine (normal_rise h) 0).lam
  | succ n ih =>
    apply Normal.lam
    apply ih
    rw [grow, List.forall_mem_append]
    exact ⟨normal_rise h, by simp [normal_var]⟩

theorem args_unrise (h : Args Agree (rise l) (rise s)) : Args Agree l s := by
  induction l generalizing s with
  | nil =>
    cases s with
    | nil => exact .nil
    | cons => simp [rise] at h; cases h
  | cons a l ih =>
    cases s with
    | nil => simp [rise] at h; cases h
    | cons b s =>
      rw [rise, rise, List.map_cons, List.map_cons] at h
      cases h with
      | cons e h =>
        have k := e.ren Nat.pred
        rw [ren_ren,ren_ren] at k
        change Agree (a.ren id) (b.ren id) at k
        rw [ren_id,ren_id] at k
        exact .cons k (ih h)

theorem Agree.box_inv (e : Agree (box i l) (box j s)) :
    i = j ∧ Args Agree l s := by
  induction i generalizing j l s with
  | zero =>
    cases j with
    | zero =>
      have h := e.fresh.move (fresh_lam _) (fresh_lam _)
      exact ⟨rfl,args_unrise h.spine_var.2⟩
    | succ j =>
      have h := e.fresh.move (fresh_lam _) (fresh_lam _)
      exact False.elim ((box_header j _).incompatible (Head.spine _ _) h.symm)
  | succ i ih =>
    cases j with
    | zero =>
      have h := e.fresh.move (fresh_lam _) (fresh_lam _)
      exact False.elim ((box_header i _).incompatible (Head.spine _ _) h)
    | succ j =>
      have h := e.fresh.move (fresh_lam _) (fresh_lam _)
      obtain ⟨rfl,a⟩ := ih h
      exact ⟨rfl,args_unrise (args_unsnoc a)⟩

end HOmega.Probe
