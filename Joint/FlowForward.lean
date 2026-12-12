import Joint.Kernel
import Joint.FlowBlock
import HOmega.WellFounded
import HOmega.Projection

/-! # Bar induction and the common Böhm tree -/

namespace Joint

open HOmega HOmega.Encoding HOmega.T

variable {a : Code} {s : Nat} {p q x l r : T}

private theorem queried (b : BetaRed p (branch l r)) (hp : p.Ground)
    (hl : l.Ground) (hr : r.Ground) (hx : x.Ground) :
    H (p ⬝ x) (pair l (Bohm.fork x r)) :=
  .red (hp.app hx) (BetaRed.red ((b.left x).trans (branch_query hl.closed hr.closed hx.closed)))

/-- A right step advances both the clock and the counter. Left successors
    need the induction hypothesis at every clock, always at counter zero. -/
private theorem scan (hs : a.mem s) (t : Nat)
    (next : ∀ n j, H (value a t j (a.next s n) 0) (refAt j 0))
    (j n m : Nat) {x : T} (hx : x.Ground) (stop : ¬Sol (spine x (List.replicate m omegaT))) :
    H (value a t j s n ⬝ x) (refAt j n ⬝ x) := by
  apply (queried (value_branch t j n hs) (value_ground ..) (value_ground ..)
    (value_ground ..) hx).trans
  refine H.trans ((next n (j+1)).pair ?_)
    (queried (ref_branch j n) (refAt_ground ..) (refAt_ground ..) (refAt_ground ..) hx).symm
  cases m with
  | zero =>
    have u := (value_ground a t (j+1) s (n+1)).app (hx.app omegaT_ground)
    have v := (refAt_ground (j+1) (n+1)).app (hx.app omegaT_ground)
    exact H.uns (hx.app u) (hx.app v)
      (fun h => stop (Sol.head (l := [_]) h (by simpa using u)))
      (fun h => stop (Sol.head (l := [_]) h (by simpa using v)))
  | succ m =>
    exact (scan hs t next (j+1) (n+1) m (hx.app omegaT_ground) stop).right hx
termination_by m

/-- A well-founded subtree agrees with the reference at the same clock. -/
theorem forward (h : Bar a s) (t j : Nat) :
    H (value a t j s 0) (refAt j 0) := by
  induction h generalizing j with
  | @intro s _ ih =>
    by_cases hs : a.mem s
    · apply H.omega (value_ground ..) (refAt_ground ..)
      intro x hx
      obtain ⟨m,e⟩ := exhaust x hx
      exact scan hs t (ih hs) j 0 m hx e
    · exact H.red (value_ground ..) (value_inactive t j 0 hs).red

/-- All program states, including all clocks and all choices of tag. -/
inductive Family : T → Prop where
  | input (a : Code) (t j s n : Nat) : Family (value a t j s n)
  | base (j n : Nat) : Family (refAt j n)

theorem Family.ground (h : Family p) : p.Ground := by
  cases h with
  | input => exact value_ground ..
  | base => exact refAt_ground ..

theorem Family.focus (h : Family p) : ∃ q, Focus none p q := by
  have nums (k : Nat) : Ready (num k) := ⟨num_ground k,num_nf k⟩
  cases h with
  | input a t j s n =>
    have f := Focus.self (U_ready a t).2 (U_root a t).one
    exact ⟨_,(((f.extend gamma_ready).extend (tick_ready j)).extend (nums s)).extend (nums n)⟩
  | base j n =>
    have f := Focus.self V_ready.2 V_root.one
    exact ⟨_,(((f.extend gamma_ready).extend (tick_ready j)).extend (nums 0)).extend (nums n)⟩

theorem Family.split (h : Family p) :
    ∃ l r, Family l ∧ Family r ∧ BetaRed p (branch l r) := by
  cases h with
  | base j n => exact ⟨_,_,.base (j+1) 0,.base (j+1) (n+1),ref_branch j n⟩
  | input a t j s n =>
    by_cases hs : a.mem s
    · exact ⟨_,_,.input a t (j+1) _ 0,.input a t (j+1) s (n+1),value_branch t j n hs⟩
    · exact ⟨_,_,.base (j+1) 0,.base (j+1) 1,(value_inactive t j n hs).trans (ref_branch j 0)⟩

theorem Family.sol (h : Family p) : Sol p := by
  obtain ⟨_,_,hl,hr,e⟩ := h.split
  exact (branch_sol hl.ground.closed hr.ground.closed).back e.red

theorem Family.bohm (hp : Family p) (hq : Family q) : Bohm.EqBT p q := by
  apply Bohm.eq_of_stream (R := fun x y => Family x ∧ Family y)
    (fun h => ⟨h.1.ground,h.2.ground⟩) _ ⟨hp,hq⟩
  intro x y h
  obtain ⟨l,r,a,b,c⟩ := h.1.split
  obtain ⟨l',r',a',b',c'⟩ := h.2.split
  exact ⟨l,l',r,r',⟨a,a'⟩,⟨b,b'⟩,c,c'⟩

end Joint
