import HOmega.Theory
import HOmega.Projection
import HOmega.Transfer

namespace HOmega
open Run

abbrev RedArgs := Args (Red none)

namespace RedArgs
variable {x y : T} {l r s : List T}

theorem id (l : List T) : RedArgs l l := (Args.refl l).red

theorem comp (h : RedArgs l r) (g : RedArgs r s) : RedArgs l s := by
  induction h generalizing s with
  | nil => exact g
  | cons e _ ih =>
    cases g with
    | cons a z => exact .cons (e.trans a) (ih z)

theorem spine (e : RedArgs l r) (h : Red none x y) :
    Red none (spine x l) (spine y r) := by
  induction e generalizing x y with
  | nil => exact h
  | cons a _ ih => exact ih (h.app a)

theorem snoc (h : RedArgs l r) (x : T) : RedArgs (l ++ [x]) (r ++ [x]) := by
  induction h with
  | nil => exact .cons .refl .nil
  | cons a _ ih => exact .cons a ih

theorem append (h : RedArgs l r) (s : List T) : RedArgs (l ++ s) (r ++ s) := by
  induction h with
  | nil => exact id _
  | cons e _ ih => exact .cons e ih

theorem replace_one (rig : Rigid) (h : H x y) {p z : T} (hp : p.Closed)
    (nz : NF z) (e : Red none (p.fill x) z) : Red none (p.fill y) z :=
  rig ((h.symm.ctx hp).trans (.red (hp.fill_ground h.ground.1) e)) nz

theorem replace (rig : Rigid) (h : H x y) (hl : ∀ u ∈ l, u.Closed)
    (nr : ∀ u ∈ r, NF u) (e : RedArgs (l.map (·.fill x)) r) : RedArgs (l.map (·.fill y)) r := by
  induction l generalizing r with
  | nil => exact e
  | cons p l ih =>
    rw [List.forall_mem_cons] at hl
    rw [List.map_cons] at e
    cases e with
    | cons a z =>
      rw [List.forall_mem_cons] at nr
      exact .cons (replace_one rig h hl.1 nr.1 a) (ih hl.2 nr.2 z)

end RedArgs

theorem map_fill_pure (x : T) {l : List T} (h : ∀ p ∈ l, p.Pure) :
    l.map (·.fill x) = l := by
  exact List.map_congr_left (g := id) (fun p hp => (h p hp).fill x) |>.trans (List.map_id _)

theorem spine_fill_pure (x p : T) {l : List T} (h : ∀ u ∈ l, u.Pure) :
    (spine p l).fill x = spine (p.fill x) l := by rw [spine_fill, map_fill_pure _ h]

namespace Flow
variable {f : Flow} {w p q x y b : T} {t : Nat} {l : List T}

/-- Compare the head and all pending arguments through a common stream offset. -/
def Hit (f : Flow) (w p : T) (l : List T) (t : Nat) :=
  Red none p w ∧ ∃ k m, t ≤ m ∧ f.b k ≤ m ∧
    RedArgs (l ++ seg f.A t m) (w :: (f.tail k ++ seg f.A (f.b k) m))

def Obs (f : Flow) (w p : T) (l : List T) (t : Nat) :=
  f.Good none (w ⬝ w) t (spine p l)

theorem Hit.obs (h : f.Hit w p l t) : f.Obs w p l t := by
  obtain ⟨e,k,m,u,v,g⟩ := h
  refine ⟨k,m,u,v,?_⟩
  have z := RedArgs.spine g e
  rwa [spine_append,spine,spine_append] at z

theorem hit_back (f : Flow) (w : T) : Back (f.Hit w) := by
  rintro p q L R t h a ⟨e,k,m,u,v,g⟩
  exact ⟨h.trans e,k,m,u,v,RedArgs.comp (RedArgs.append a _) g⟩

theorem hit_shift (f : Flow) (w : T) : Shift f.A (f.Hit w) := by
  rintro p L t ⟨e,k,m,u,v,g⟩
  refine ⟨e,k,m+1,by omega,by omega,?_⟩
  rw [List.append_assoc, List.cons_append, List.nil_append, ← seg_head f.A (show t < m+1 by omega),
      seg_add _ u, seg_add _ v, ← List.append_assoc, ← List.append_assoc]
  exact RedArgs.snoc g _

theorem Hit.replace (h : f.Hit w (p.fill x) (l.map (·.fill x)) t)
    (rig : Rigid) (e : H x y) (n : NF w)
    (hp : p.Closed) (hl : ∀ u ∈ l, u.Closed) : f.Hit w (p.fill y) (l.map (·.fill y)) t := by
  obtain ⟨a,k,m,s,r,c⟩ := h
  refine ⟨RedArgs.replace_one rig e hp n a,k,m,s,r,?_⟩
  have he (z : T) : (l ++ seg f.A t m).map (·.fill z) = l.map (·.fill z) ++ seg f.A t m := by
    rw [List.map_append,map_fill_pure _ (f.seg_pure t m)]
  rw [← he] at c ⊢
  refine RedArgs.replace rig e ?_ ?_ c
  · intro u hu
    rcases List.mem_append.mp hu with h|h
    · exact hl _ h
    · exact (f.seg_ground t m _ h).1
  · rw [List.forall_mem_cons]
    refine ⟨n,?_⟩
    intro u hu
    rcases List.mem_append.mp hu with h|h
    · exact (f.payload _ _ h).2
    · exact (f.seg_ready _ _ _ h).2

theorem run_spine {A : Nat → T} {hit : T → List T → Nat → Prop} {l r : List T}
    (h : Run A hit p (l ++ r) t) : Run A hit (spine p l) r t := by
  induction l generalizing p with
  | nil => exact h
  | cons q l ih => exact ih (.push h)

theorem runs_target (f : Flow) (w : T) (k m : Nat) (v : f.b k ≤ m) :
    Run f.A (f.Hit w) (spine (f.node (w ⬝ w) k) (seg f.A (f.b k) m)) [] m := by
  rw [node, ← spine_append]
  change Run f.A (f.Hit w) (spine w (w :: (f.tail k ++ _))) [] m
  apply run_spine
  apply Run.hit
  refine ⟨.refl,k,m,Nat.le_refl _,v,?_⟩
  rw [seg_same,List.append_nil,List.append_nil]
  exact RedArgs.id _

theorem obs_fetch (h : f.Obs w p (l ++ [f.A t]) (t+1)) : f.Obs w p l t := by
  apply (f.good_shift _ _ _ t).mpr
  unfold Obs at h
  rw [spine_append] at h
  exact h

theorem transfer_good (rig : Rigid) (n : NF w) (e : H x y)
    (hole : ∀ {L : List T} {u}, (∀ z ∈ L, z.Ground) → f.Obs w x L u → f.Obs w y L u)
    (hp : p.Closed) (h : f.Good none (w ⬝ w) t (p.fill x)) :
    f.Good none (w ⬝ w) t (p.fill y) := by
  obtain ⟨k,m,u,v,g⟩ := h
  have r := (f.runs_target w k m v).red (f.hit_shift w) (f.hit_back w) g
  have S : Transfer f.A (f.Hit w) (f.Obs w) x y :=
    { input := fun i => (f.inputs i).1
      push := fun z => z
      pop := fun {b a L t} z => Good.back z (Red.beta.spine L)
      fetch := fun z => obs_fetch z
      hit := fun a l z => (Hit.replace z rig e n a l).obs
      hole := hole }
  let c := spine p (seg f.A t m)
  have hc : c.Closed := hp.spine fun a h => (f.seg_ground _ _ a h).1
  have he (z : T) : c.fill z = spine (p.fill z) (seg f.A t m) := spine_fill_pure _ _ (f.seg_pure _ _)
  rw [← he] at r
  have hv := Run.transfer (p := c) (L := []) r S e.ground.1 e.ground.2 hc (by simp)
  rw [he] at hv
  exact (f.good_prefix _ _ _ u).mpr hv

end Flow
end HOmega
