import Joint.Kernel
import Joint.ClockSem
import Joint.SemBranch
import Joint.SemRecursion

/-!
# Common Scott value of the clocked tree states

The reference and all inputs share a single transition argument. An exit
passes through the reference at the same depth, so its unfolding has two
copies of the same guard. Both disappear at the actual clock, and the outer
one suffices at a cut.
-/

namespace Joint

open HOmega HOmega.Encoding HOmega.T

universe u
variable {D : Type u} [CompletePartialOrder D] (M : Scott.Model D) (z : D)

private inductive ClockState where
  | base (n : ℕ)
  | input (a : Code) (t s n : ℕ)

namespace ClockState

private def term (q : ClockState) (j : ℕ) (f : T) : T :=
  match q with
  | .base n => refWith f j n
  | .input a t s n => valueWith f a t j s n

private theorem closed (q : ClockState) (j : ℕ) : (q.term j atom).Closed := by
  cases q with
  | base n => exact refWith_closed (f := atom) trivial j n
  | input a t s n => exact valueWith_closed (f := atom) trivial a t j s n

private theorem ground (q : ClockState) (j : ℕ) : (q.term j gamma).Ground := by
  cases q with
  | base n => exact refAt_ground j n
  | input a t s n => exact value_ground a t j s n

private theorem fill (q : ClockState) (j : ℕ) : (q.term j atom).fill gamma = q.term j gamma := by
  cases q with
  | base n => exact refWith_fill gamma j n
  | input a t s n => exact valueWith_fill gamma a t j s n

/-- An ordinary transition contributes one guard. An exit contributes two. -/
private theorem unfold_step (q : ClockState) (j : ℕ) :
    ∃ (l r : ClockState) (k : ℕ), BetaRed (q.term j atom)
      ((fun p => atom ⬝ tick j ⬝ p)^[k + 1]
        (branch (l.term (j + 1) atom) (r.term (j + 1) atom))) := by
  have hf : atom.Closed := trivial
  cases q with
  | base n =>
    exact ⟨.base 0, .base (n + 1), 0, refWith_branch hf j n⟩
  | input a t s n =>
    by_cases hs : a.mem s
    · exact ⟨.input a t (a.next s n) 0, .input a t s (n + 1), 0,
        valueWith_branch hf t j n hs⟩
    · exact ⟨.base 0, .base 1, 1, (valueWith_inactive hf t j n hs).trans
        ((refWith_branch hf j 0).right _)⟩

private def observe (q : ClockState) (j : ℕ) (f : D) : D := val M f (q.term j atom)

private theorem at_gamma (q : ClockState) (j : ℕ) :
    observe M q j (val M z gamma) = val M z (q.term j gamma) := by
  rw [observe, ← val_fill M z (q.closed j) gamma_closed, q.fill]

private theorem equation (q : ClockState) (j : ℕ) :
    ∃ (l r : ClockState) (k : ℕ), ∀ f : D,
      observe M q j f = (M.app (M.app f (val M z (tick j))))^[k + 1]
        (branchOp M (observe M l (j + 1) f) (observe M r (j + 1) f)) := by
  obtain ⟨l, r, k, h⟩ := q.unfold_step j
  refine ⟨l, r, k, fun f => ?_⟩
  have comm : Function.Semiconj (val M f) (fun p => atom ⬝ tick j ⬝ p)
      (M.app (M.app f (val M z (tick j)))) := by
    intro p
    rw [val_app, val_app, val_atom, val_pure M f (tick_ground j), val_pure M z (tick_ground j)]
  refine ((sound M f h).trans (comm.iterate_right (k + 1) _)).trans ?_
  rw [val_branch M f (l.closed _) (r.closed _)]
  rfl

private theorem lub (q : ClockState) (j : ℕ) :
    IsLUB (Set.range (fun n : ℕ => (fun x => branchOp M x x)^[n] (M.den Scott.Witness.head)))
      (val M z (q.term j gamma)) := by
  obtain ⟨c, hc, hlim, hI, hcut⟩ := gamma_cuts M z
  rw [← at_gamma]
  refine state_lub _ _ (observe M) (Set.range_nonempty c) hc.directed_le.directedOn_range
    hlim (fun p d => sc_val M (p.term d atom)) ?_ ?_ ?_ ?_ q j
  · rintro _ ⟨i, rfl⟩
    refine ⟨i, fun p d hd => ?_⟩
    obtain ⟨l, r, k, h⟩ := equation M z p d
    rw [h, Function.iterate_succ_apply']
    exact (M.app_mono (hcut i d hd) le_rfl).trans ((Scott.Witness.den_head_small M).below _).2
  · rintro _ ⟨i, rfl⟩ p d x hx
    obtain ⟨l, r, k, h⟩ := equation M z p d
    have hle : M.app (M.app (c i) (val M z (tick d))) ≤ id :=
      fun y => (M.app_mono (hI i d) le_rfl).trans (Scott.Witness.apply_I M y).le
    rw [h]
    exact (Function.iterate_le_id_of_le_id hle _ _).trans (branchOp_mono M (hx l) (hx r))
  · intro p d
    rw [at_gamma]
    exact val_minimum M z (p.ground d)
  · intro p d x hx
    obtain ⟨l, r, k, h⟩ := equation M z p d
    rw [h, gamma_tick M z d, Function.iterate_fixed (Scott.Witness.apply_I M _)]
    exact branchOp_mono M (hx l) (hx r)

end ClockState

/-- The common value as the supremum of the diagonal iterates. -/
theorem scott_lub :
    IsLUB (Set.range (fun n : ℕ => (fun x => branchOp M x x)^[n] (M.den Scott.Witness.head)))
      (val M z (refAt 0 0)) :=
  ClockState.lub M z (.base 0) 0

/-- Every reference state has the value of the initial reference. -/
theorem scott_refAt (j n : ℕ) :
    val M z (refAt j n) = val M z (refAt 0 0) :=
  (ClockState.lub M z (.base n) j).unique (scott_lub M z)

/-- The Scott value is independent of the tree, tag, depth, node and child index. -/
theorem scott_value (a : Code) (t j s n : ℕ) :
    val M z (value a t j s n) = val M z (refAt 0 0) :=
  (ClockState.lub M z (.input a t s n) j).unique (scott_lub M z)

/-- The common value is the least diagonal fixed point above the minimum
closed denotation. -/
theorem scott_least :
    IsLeast {x | M.den Scott.Witness.head ≤ x ∧ branchOp M x x = x} (val M z (refAt 0 0)) := by
  refine ⟨⟨val_minimum M z ref_ground, ?_⟩, ?_⟩
  · have e := sound M z (ref_branch 0 0)
    rw [val_branch M z (refAt_ground _ _).closed (refAt_ground _ _).closed,
      scott_refAt M z 1 0, scott_refAt M z 1 1] at e
    exact e.symm
  · rintro x ⟨hx, hfix⟩
    apply (scott_lub M z).2
    rintro _ ⟨n, rfl⟩
    have hm : Monotone (fun y => branchOp M y y) :=
      fun _ _ h => branchOp_mono M h h
    exact (hm.iterate n hx).trans_eq
      (Function.iterate_fixed (f := fun y => branchOp M y y) hfix n)

end Joint
