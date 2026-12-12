import Joint.FlowForward
import HOmega.TreeTheorem

/-!
# Projection along an infinite path

Each block advances the clock by its digit plus one. The same projection
works after replacing the recursive self-application by the distinguished
atom. A hit on a different kernel would erase that atom.
-/

namespace Joint

open HOmega HOmega.Encoding HOmega.T

variable {a b : Code} {s z t u j : Nat} {x y w body : T}

private theorem run_closed (hx : x.Closed) (j s n : Nat) :
    (runAt x j s n).Closed :=
  (((hx.app gamma_closed).app (tick_closed _)).app (num_closed _)).app (num_closed _)

/-- The block starts just after the root contraction and ends just before
    the next one. Only restarts depend on the chosen unfolding rule. -/
private theorem project_run {R : T → T → Prop}
    (embed : ∀ {p q}, BetaRed p q → Steps R p q) (hx : x.Closed)
    (restart : ∀ xs, Steps R (spine x xs) (spine y xs)) (j s m : Nat)
    (next : Nat → Nat)
    (split : ∀ k n, BetaRed (runAt y k s n)
      (branch (runAt x (k+1) (next n) 0) (runAt x (k+1) s (n+1)))) :
    Steps R (spine (runAt y j s 0) (block m)) (runAt x (j+m+1) (next m) 0) :=
  project_block m (p := fun n => runAt y (j+n) s n)
    (l := fun n => runAt x (j+n+1) (next n) 0)
    (r := fun n => runAt x (j+n) s n)
    (fun _ => run_closed hx ..) (fun _ => run_closed hx ..)
    (fun _ => split _ _) embed
    (fun n xs => restart (gamma :: tick (j+n) :: num s :: num n :: xs))

theorem project_value_after (t j m : Nat) (hs : a.mem s) :
    BetaRed (spine (runAt ((UBody a t).fill (U a t ⬝ U a t)) j s 0) (block m))
      (value a t (j+m+1) (a.next s m) 0) := by
  have h := (U_ready a t).1.closed
  exact project_run (fun e => e) (h.app h)
    (BetaRed.spine (.single (U_root a t))) j s m (a.next s)
    (fun k n => UBody_branch (h.app h) t k n hs)

theorem project_ref_after (j m : Nat) :
    BetaRed (spine (runAt (VBody.fill (V ⬝ V)) j 0 0) (block m)) (refAt (j+m+1) 0) := by
  have h := V_ready.1.closed
  exact project_run (fun e => e) (h.app h) (BetaRed.spine (.single V_root)) j 0 m
    (fun _ => 0) (VBody_branch (h.app h))

/-- The ordinary projection uses only β contractions, beginning at the kernel. -/
theorem project_value_beta (t j m : Nat) (hs : a.mem s) :
    BetaRed (spine (value a t j s 0) (block m))
      (value a t (j+m+1) (a.next s m) 0) :=
  (BetaRed.spine (.single (U_root a t)) [gamma,tick j,num s,num 0] |>.spine _).trans
    (project_value_after t j m hs)

theorem project_ref_beta (j m : Nat) :
    BetaRed (spine (refAt j 0) (block m)) (refAt (j+m+1) 0) :=
  (BetaRed.spine (.single V_root) [gamma,tick j,num 0,num 0] |>.spine _).trans
    (project_ref_after j m)

private theorem fill_atom_id (b : T) : b.fill atom = b := by
  induction b <;> simp [*]

private theorem restart_atom (b : T) (xs : List T) :
    Red (some b) (spine atom xs) (spine (b.fill atom) xs) := by
  rw [fill_atom_id]
  exact Red.spine (.single (.delta rfl)) xs

/-- The two marked projections start immediately after unfolding the atom. -/
theorem project_value_marked (t j m : Nat) (hs : a.mem s) :
    Red (some (UBody a t)) (spine (runAt (UBody a t) j s 0) (block m))
      (runAt atom (j+m+1) (a.next s m) 0) := by
  have r := project_run (x := atom) upgrade trivial (restart_atom (UBody a t))
    j s m (a.next s) (fun k n => UBody_branch (x := atom) trivial t k n hs)
  rw [fill_atom_id] at r
  exact r

theorem project_ref_marked (j m : Nat) :
    Red (some VBody) (spine (runAt VBody j 0 0) (block m)) (runAt atom (j+m+1) 0 0) := by
  have r := project_run (x := atom) upgrade trivial (restart_atom VBody)
    j 0 m (fun _ => 0) (VBody_branch (x := atom) trivial)
  rw [fill_atom_id] at r
  exact r

namespace Projection

/-- Clock at the beginning of block `k`. -/
def depth (m : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => j
  | k+1 => depth m j k + m k + 1

private def clocked (f : Flow) (m state : Nat → Nat) (j : Nat) : Flow :=
  { f with
    tail := fun k => [gamma, tick (depth m j k), num (state k), num 0]
    payload := by
      intro k
      simp only [List.forall_mem_cons]
      exact ⟨gamma_ready,tick_ready _,⟨num_ground _,num_nf _⟩,⟨num_ground _,num_nf _⟩,by simp⟩ }

/-- The data consumed by the finite-hit theorem for an unmarked target. -/
private structure Target (m state : Nat → Nat) (w body : T) : Prop where
  ready : Ready w
  root : Beta (w ⬝ w) (body.fill (w ⬝ w))
  member : ∀ k j, Family (runAt (w ⬝ w) j (state k) 0)
  resume : ∀ k j, Red none
    (spine (runAt (body.fill (w ⬝ w)) j (state k) 0) (block (m k)))
    (runAt (w ⬝ w) (j+m k+1) (state (k+1)) 0)

private theorem reference (m : Nat → Nat) : Target m (fun _ => 0) V VBody := by
  refine ⟨V_ready,V_root,fun _ j => .base j 0,?_⟩
  intro k j
  exact (project_ref_after j (m k)).red

private theorem moving (p : Path a) (t : Nat) : Target p.m p.s (U a t) (UBody a t) := by
  refine ⟨U_ready a t,U_root a t,fun _ _ => .input a t _ _ _,?_⟩
  intro k j
  rw [p.next]
  exact (project_value_after t j (p.m k) (p.live k)).red

private theorem marked (p : Path a) {f : Flow} (hb : ∀ k, f.block k = block (p.m k))
    (t j : Nat) : Route (clocked f p.m p.s j) (some (UBody a t)) atom (UBody a t) := by
  refine ⟨?_, Focus.atom _, ?_⟩
  · intro x h
    rw [← Option.some.inj h]
    exact UBody_closed a t
  · intro k
    have r := project_value_marked t (depth p.m j k) (p.m k) (p.live k)
    rw [← p.next, ← hb] at r
    exact r

/-- Every βη-reduct after a finite prefix of the path stream still contains
    the literal kernel self-application. The context witnessing the occurrence
    has at least one hole, even if the prefix ends inside a block. -/
theorem marker (p : Path a) {f : Flow} (hb : ∀ k, f.block k = block (p.m k))
    (t j m : Nat) (h : Red none (spine (value a t j (p.s 0) 0) (seg f.A 0 m)) y) :
    ∃ c : T, ¬c.Pure ∧ c.fill (U a t ⬝ U a t) = y := by
  let g := clocked f p.m p.s j
  have erase : (spine (g.node atom 0) (seg g.A 0 m)).fill (U a t ⬝ U a t) =
      spine (value a t j (p.s 0) 0) (seg f.A 0 m) := by
    unfold Flow.node
    rw [spine_fill_pure _ _ (g.seg_pure _ _),
      spine_fill_pure _ _ (fun v hv => (g.payload 0 v hv).1.pure)]
    rfl
  rw [← erase] at h
  have hu := U_ready a t
  obtain ⟨c,r,e⟩ := h.mark hu.1 hu.2 ⟨_,rfl⟩ (U_root a t).one
  have start := Flow.Good.start g (some (UBody a t)) atom 0
  rw [g.start] at start
  have hit := (g.good_prefix _ _ _ (Nat.zero_le m)).mp start
  exact ⟨c,((marked p hb t j).preserve hit r).has_atom,e⟩

private theorem separate_target (p : Path a) {state : Nat → Nat}
    (target : Target p.m state w body) (ne : U a t ≠ w) (j i : Nat) :
    ¬H (value a t j (p.s 0) 0) (runAt (w ⬝ w) i (state 0) 0) := by
  obtain ⟨f,_,hb⟩ := p.stream
  let g := clocked f p.m state i
  have r : Route g none (w ⬝ w) (body.fill (w ⬝ w)) := by
    refine ⟨valid_none, Focus.self target.ready.2 target.root.one, ?_⟩
    intro k
    have e := target.resume k (depth p.m i k)
    rw [← hb] at e
    exact e
  have sol (k : Nat) : Sol (g.node (w ⬝ w) k) := (target.member k (depth p.m i k)).sol
  intro h
  have start := Flow.Good.start g none (w ⬝ w) 0
  rw [g.start] at start
  have hit := (Flow.sound rigid target.ready.2 r sol h.symm 0).mp start
  obtain ⟨k,m,_,_,e⟩ := hit
  obtain ⟨c,used,erase⟩ := marker p hb t j m e
  rw [Flow.node, ← spine_append] at erase
  have hu := U_ready a t
  apply used
  apply unmark_target hu.1 hu.2 ⟨_,rfl⟩ target.ready.2 ne _ erase
  intro v hv
  rcases List.mem_append.mp hv with arg | arg
  · exact (g.payload k v arg).2
  · exact (g.seg_ready _ _ v arg).2

end Projection

open Projection

theorem separate (p : Path a) (t j i : Nat) :
    ¬H (value a t j (p.s 0) 0) (refAt i 0) :=
  separate_target p (reference p.m) (V_ne_U a t).symm j i

theorem bar_of_ref {i : Nat} (e : H (value a t j s 0) (refAt i 0)) : Bar a s := by
  by_contra h
  obtain ⟨p,rfl⟩ := path_of_not_bar h
  exact separate p t j i e

/-- The reference class detects well-foundedness. -/
theorem reduction (a : Code) (t j s : Nat) :
    H (value a t j s 0) (refAt j 0) ↔ Bar a s :=
  ⟨bar_of_ref,fun h => forward h t j⟩

private theorem apply_block (e : H x y) (m : Nat) :
    H (spine x (block m)) (spine y (block m)) := by
  have hl := block_ground m
  generalize block m = l at *
  induction l generalizing x y with
  | nil => exact e
  | cons r l ih =>
    rw [List.forall_mem_cons] at hl
    exact ih (e.left hl.1) hl.2

/-- If the first input has an infinite path, equality forces the second
    program to stay live along the same digits. Exiting at a finite stage
    would put the remaining subtree of the first input in the reference class. -/
theorem bar_of_distinct {i : Nat} (ne : U a t ≠ U b u)
    (h : H (value a t j s 0) (value b u i z 0)) : Bar a s := by
  by_contra bad
  obtain ⟨p,rfl⟩ := path_of_not_bar bad
  let state := Nat.rec (motive := fun _ => Nat) z (fun k r => b.next r (p.m k))
  let matchAt (k : Nat) :=
    H (value a t (depth p.m j k) (p.s k) 0) (value b u (depth p.m i k) (state k) 0)
  have live (k : Nat) (e : matchAt k) : b.mem (state k) := by
    by_contra exit
    have g := H.red e.ground.2 (value_inactive u _ 0 exit).red
    exact (bar_of_ref (e.trans g)).no_path p rfl
  have all (k : Nat) : matchAt k := by
    induction k with
    | zero => exact h
    | succ k ih =>
      have e := apply_block ih (p.m k)
      have l := H.red e.ground.1 (project_value_beta t _ (p.m k) (p.live k)).red
      have r := H.red e.ground.2 (project_value_beta u _ (p.m k) (live k ih)).red
      unfold matchAt
      rw [p.next]
      exact l.symm.trans (e.trans r)
  let q : Path b := ⟨state, p.m, fun k => live k (all k), fun _ => rfl⟩
  exact separate_target p (moving q u) ne j i h

/-- At a common clock, two distinct kernels agree exactly when both
    starting nodes are well-founded. -/
theorem pair_reduction (ne : U a t ≠ U b u) (j s z : Nat) :
    H (value a t j s 0) (value b u j z 0) ↔ Bar a s ∧ Bar b z :=
  ⟨fun h => ⟨bar_of_distinct ne h,bar_of_distinct ne.symm h.symm⟩,
    fun h => (forward h.1 t j).trans (forward h.2 u j).symm⟩

end Joint
