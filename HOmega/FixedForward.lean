import HOmega.FixedKernel
import HOmega.Bohm
import HOmega.WellFounded

namespace HOmega.Fixed
open T Encoding

variable {a : Code} {s n : Nat} {x l t p q : T}

private theorem query_eq (h : BetaRed p (Encoding.branch l t))
    (hp : p.Ground) (hl : l.Ground) (ht : t.Ground) (hx : x.Ground) :
    H (p ⬝ x) (pair l (Bohm.fork x t)) := by
  have e := (h.left x).trans (Bohm.branch_app x hl.closed ht.closed)
  rw [hx.closed.ren] at e
  exact H.red (hp.app hx) (BetaRed.red e)

private theorem scan (hs : a.mem s) (next : ∀ j, H (value a (a.next s j) 0) ref)
    (n m : Nat) (hx : x.Ground) (stop : ¬Sol (spine x (List.replicate m omegaT))) :
    H (value a s n ⬝ x) (refAt n ⬝ x) := by
  induction m generalizing x n with
  | zero =>
    have u := (value_ground a s (n+1)).app (hx.app omegaT_ground)
    have v := (refAt_ground (n+1)).app (hx.app omegaT_ground)
    have r : H (Bohm.fork x (value a s (n+1))) (Bohm.fork x (refAt (n+1))) :=
      H.uns (hx.app u) (hx.app v)
        (fun h => stop (Sol.head (l := [_]) h (by simpa using u)))
        (fun h => stop (Sol.head (l := [_]) h (by simpa using v)))
    exact (query_eq (value_branch n hs) (value_ground _ _ _) (value_ground _ _ _)
      (value_ground _ _ _) hx).trans (((next n).pair r).trans
        (query_eq (ref_branch n) (refAt_ground _) ref_ground (refAt_ground _) hx).symm)
  | succ m ih =>
    have r := (ih (n+1) (hx.app omegaT_ground) stop).right hx
    exact (query_eq (value_branch n hs) (value_ground _ _ _) (value_ground _ _ _)
      (value_ground _ _ _) hx).trans (((next n).pair r).trans
        (query_eq (ref_branch n) (refAt_ground _) ref_ground (refAt_ground _) hx).symm)

/-- Bar induction into one fixed equivalence class. -/
theorem forward (h : Bar a s) : H (value a s 0) ref := by
  induction h with
  | @intro s _ ih =>
    by_cases hs : a.mem s
    · apply H.omega (value_ground a s 0) ref_ground
      intro x hx
      obtain ⟨m,e⟩ := exhaust x hx
      exact scan hs (ih hs) 0 m hx e
    · exact H.red (value_ground a s 0) (value_inactive 0 hs).red

/-- All tested states, for all programs at once, share the reference tree. -/
inductive Family : T → Prop where
  | input (a : Code) (s n : Nat) : Family (value a s n)
  | base (n : Nat) : Family (refAt n)

theorem Family.ground (h : Family p) : p.Ground := by
  cases h with
  | input a s n => exact value_ground a s n
  | base n => exact refAt_ground n

theorem Family.split (h : Family p) :
    ∃ l t, Family l ∧ Family t ∧ BetaRed p (Bohm.branch l t) := by
  cases h with
  | base n => exact ⟨_,_,.base 0,.base (n+1),ref_branch n⟩
  | input a s n =>
    by_cases hs : a.mem s
    · exact ⟨_,_,.input a _ 0,.input a s (n+1),value_branch n hs⟩
    · exact ⟨_,_,.base 0,.base 1,(value_inactive n hs).trans (ref_branch 0)⟩

theorem Family.bohm (hp : Family p) (hq : Family q) : Bohm.EqBT p q := by
  apply Bohm.eq_of_stream (R := fun p q => Family p ∧ Family q)
    (fun h => ⟨h.1.ground,h.2.ground⟩) _ ⟨hp,hq⟩
  intro u v e
  obtain ⟨l,t,a,b,c⟩ := e.1.split
  obtain ⟨l',t',a',b',c'⟩ := e.2.split
  exact ⟨l,l',t,t',⟨a,a'⟩,⟨b,b'⟩,c,c'⟩

theorem bohm (a : Code) (s : Nat) : Bohm.EqBT (value a s 0) ref :=
  Family.bohm (.input a s 0) (.base 0)

end HOmega.Fixed
