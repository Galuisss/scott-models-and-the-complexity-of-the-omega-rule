import HOmega.MachineProbeBudget

namespace HOmega.Probe
open T Run

variable {p q r x y b u v : T} {i j k n m : Nat} {l s : List T}

/-- Agreement on all sufficiently long tupling probes. -/
def Monitor (p q : T) : Prop :=
  ∃ N, ∀ n, N ≤ n → Agree (p.fill (tuple n)) (q.fill (tuple n))

theorem Monitor.sample (h : Monitor p q) : ∃ n, Agree (p.fill (tuple n)) (q.fill (tuple n)) := by
  obtain ⟨n,w⟩ := h
  exact ⟨n,w n (Nat.le_refl _)⟩

theorem Monitor.head (h : Monitor p q) : ∃ u, Red none p u ∧ HNF u := by
  obtain ⟨n,a⟩ := h.sample
  obtain ⟨_,nf,e⟩ := a.left
  exact Red.hasHead (tuple_ground n) e nf

theorem Monitor.move (h : Monitor p q) (e : Red none p x) (f : Red none q y) : Monitor x y := by
  obtain ⟨n,u⟩ := h
  exact ⟨n,fun i hi => (u i hi).move (red_fill e (tuple_ground _).1)
    (red_fill f (tuple_ground _).1)⟩

theorem Monitor.peel (h : Monitor (lams k p) q) : Monitor p (peel k q) := by
  obtain ⟨n,u⟩ := h
  refine ⟨n,fun i hi => ?_⟩
  have a := u i hi
  rw [fill_lams] at a
  rw [fill_peel _ _ (tuple_ground _).closed]
  exact (a.peel k).move (peel_lams _ _) .refl

theorem Monitor.fresh (h : Monitor p (.lam q)) : Monitor (fresh p) q := by
  obtain ⟨n,u⟩ := h
  refine ⟨n,fun i hi => ?_⟩
  have a := u i hi
  rw [fill_lam] at a
  rw [fill_fresh _ (tuple_ground _).closed]
  exact a.fresh.move .refl (fresh_lam _)

theorem Monitor.atom_var (h : Monitor (spine .atom l) p) (e : Head i p) : False := by
  obtain ⟨n,u⟩ := h
  let m := max n l.length
  have a := u m (Nat.le_max_left ..)
  rw [spine_fill, fill_atom] at a
  have g : (l.map (·.fill (tuple m))).length ≤ m := by
    rw [List.length_map]
    exact Nat.le_max_right ..
  exact (box_header _ _).incompatible (e.fill _) (a.move (tuple_apply g) .refl)

/-- A flat spine is a variable applied only to variables. -/
inductive Flat : T → Prop where
  | var {i : Nat} : Flat (.var i)
  | app {p : T} {j : Nat} : Flat p → Flat (p ⬝ .var j)

theorem Flat.head (h : Flat p) : ∃ i, Head i p := by
  induction h with
  | var => exact ⟨_,.var⟩
  | app _ ih =>
    obtain ⟨i,h⟩ := ih
    exact ⟨i,.app h⟩

theorem Flat.pure (h : Flat p) : p.Pure := by
  induction h with
  | var => trivial
  | app _ ih => exact ⟨ih,trivial⟩

theorem Flat.ren (h : Flat p) (f : Nat → Nat) : Flat (p.ren f) := by
  induction h with
  | var => exact .var
  | app _ ih => exact .app ih

theorem Flat.peel (h : Flat p) (k : Nat) : Flat (peel k p) := by
  induction k generalizing p with
  | zero => exact h
  | succ k ih => exact ih (.app (h.ren Nat.succ))

theorem flat_reflect (hp : Head i p) (hq : Flat q) (h : Monitor p q)
    (e : Batch n (p.fill (tuple m)) q)
    (ih : ∀ {a : T} {j : Nat}, Monitor a (.var j) →
      Batch n (a.fill (tuple m)) (.var j) → Red none a (.var j)) :
    Red none p q := by
  induction hq generalizing p with
  | var => exact ih h e
  | @app q j hq rec =>
    cases hp with
    | var =>
      have g : Red none (.var i) (q ⬝ .var j) := e.red
      cases g with
      | step f _ => cases f
    | @app p a hp =>
      obtain ⟨k,hv⟩ := hq.head
      obtain ⟨N,hh⟩ := h
      have parts (r : Nat) (hr : N ≤ r) :=
        (hh r hr).app_inv (hp.fill (tuple r)) (hv.fill (tuple r))
      obtain ⟨u,v⟩ := e.app_inv (hp.fill _)
      exact (rec hp ⟨N, fun r hr => (parts r hr).1⟩ u).app
        (ih ⟨N, fun r hr => (parts r hr).2⟩ v)

theorem nf_var (i : Nat) : NF (.var i) := by
  intro _ h
  cases h

theorem variable_budget (h : Monitor p (.var i)) (e : Batch n (p.fill (tuple m)) (.var i)) :
    Red none p (.var i) := by
  induction n using Nat.strongRecOn generalizing p i with
  | ind n ih =>
    obtain ⟨q,red,k,a,l,hl,rfl⟩ := h.head
    have u := (h.move red .refl).peel
    have f := Flat.peel (Flat.var (i := i)) k
    obtain ⟨j,hj⟩ := f.head
    rcases hl with rfl|⟨a,rfl⟩
    · exact False.elim (u.atom_var hj)
    · have d := e.project (nf_var i) (red_fill red (tuple_ground m).closed)
      rw [fill_lams] at d
      have a' := Head.spine a l
      cases k with
      | zero =>
        have e0 : Red none ((spine (.var a) l).fill (tuple m)) (.var i) := d.red
        rw [spine_fill,fill_var] at e0
        obtain ⟨rfl,h0⟩ := red_var_spine e0
        have : l = [] := by simpa using h0
        subst l
        exact red
      | succ k =>
        obtain ⟨r,eq,hd⟩ := Batch.strict d ((Root.head (a'.fill _)).lams k)
        have lt : r < n := by omega
        have ex := hd.toPeel (Head.fresh (Head.var (i := i)))
        have er := flat_reflect a' f u ex (fun hw ew => ih r lt hw ew)
        exact red.trans ((red_lams er (k+1)).trans (lams_peel _ _))

theorem Monitor.var (h : Monitor p (.var i)) : Red none p (.var i) := by
  obtain ⟨m,e⟩ := h.sample
  obtain ⟨r,b⟩ := budget (agree_var_cast (i := i) e)
  exact variable_budget h b

end HOmega.Probe
