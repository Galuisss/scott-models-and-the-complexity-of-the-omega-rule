import Joint.HetaState
import Joint.FlowPsi

/-!
# Pairwise separation in the least sensible extensional theory

The live-node hypothesis keeps the right path inside the program at every
counter value. At distinct input tags the marked self-applications differ,
even when the two trees are well founded.
-/

namespace Joint

open HOmega HOmega.Encoding HOmega.T

namespace Heta

private theorem run_closed {x : T} (hx : x.Closed) (j s n : Nat) :
    (runAt x j s n).Closed :=
  (((hx.app gamma_closed).app (tick_closed _)).app (num_closed _)).app (num_closed _)

def base : Program where
  w := V
  b := VBody
  ready := V_ready
  abs := ⟨_, rfl⟩
  closed := VBody_closed
  step := V_root.one
  node := 0
  distinct := by nofun
  unfoldRight hx j n := ⟨_, run_closed hx _ _ _, VBody_branch hx j n⟩

def input {a : Code} {s : Nat} (t : Nat) (hs : a.mem s) : Program where
  w := U a t
  b := UBody a t
  ready := U_ready a t
  abs := ⟨_, rfl⟩
  closed := UBody_closed a t
  step := (U_root a t).one
  node := s
  distinct := by nofun
  unfoldRight hx j n := ⟨_, run_closed hx _ _ _, UBody_branch hx t j n hs⟩

/-- The comparison holds even if an intermediate term of the conversion
uses the auxiliary atom. Instantiate that atom uniformly by the identity. -/
theorem of_conversion {R : T → T → Prop} (step : ∀ {p q}, R p q → One none p q)
    {p q : T} (hp : p.Pure) (hq : q.Pure) (e : Relation.EqvGen R p q) : Heta p q := by
  suffices Heta (p.fill I) (q.fill I) by rwa [hp.fill, hq.fill] at this
  clear hp hq
  induction e with
  | rel x y a => exact red (Probe.red_fill (.single (step a)) I_ground.closed) (fill_pure _ I_ground.pure)
  | refl => exact .refl (fill_pure _ I_ground.pure)
  | symm _ _ _ ih => exact .symm ih
  | trans _ _ _ _ _ ih ik => exact .trans ih ik

end Heta

variable {a b : Code} {s r t u : Nat}

theorem value_not_heta_ref (t j k : Nat) (hs : a.mem s) :
    ¬Heta (value a t j s 0) (refAt k 0) :=
  Heta.Program.separate (p := Heta.input t hs) (q := Heta.base) (V_ne_U a t).symm j k

theorem value_not_heta (ne : U a t ≠ U b u) (j k : Nat) (hs : a.mem s) (hr : b.mem r) :
    ¬Heta (value a t j s 0) (value b u k r 0) :=
  Heta.Program.separate (p := Heta.input t hs) (q := Heta.input u hr) ne j k

private theorem out_pure (a : Code) (i : Nat) : (output a i).Pure := by
  cases i with
  | zero => exact ref_ground.pure
  | succ e => exact (value_ground a e 0 (Nat.pair e 0) 0).pure

theorem output_heta (a : Code) (live : ∀ e, a.mem (Nat.pair e 0)) (i j : Nat) :
    Heta (output a i) (output a j) ↔ i = j := by
  refine ⟨fun h => ?_, fun e => e ▸ Heta.refl (out_pure a i)⟩
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ e => exact (value_not_heta_ref e 0 0 (live e) h.symm).elim
  | succ e =>
    cases j with
    | zero => exact (value_not_heta_ref e 0 0 (live e) h).elim
    | succ k =>
      apply congrArg Nat.succ
      apply U_injective a
      exact Classical.byContradiction fun ne => value_not_heta ne 0 0 (live e) (live k) h

private theorem applied_pure (a : Code) (i : Nat) : (psi a ⬝ num i).Pure :=
  ⟨(psi_ready a).1.pure, num_pure i⟩

theorem psi_heta (a : Code) (live : ∀ e, a.mem (Nat.pair e 0)) (i j : Nat) :
    Heta (psi a ⬝ num i) (psi a ⬝ num j) ↔ i = j := by
  have h (n : Nat) := Heta.red (psi_beta a n).red (applied_pure a n)
  rw [← output_heta a live]
  exact ⟨fun e => (h i).symm.trans (e.trans (h j)),
    fun e => (h i).trans (e.trans (h j).symm)⟩

private theorem conversion_iff {R : T → T → Prop} (step : ∀ {p q}, R p q → One none p q)
    {f : Nat → T} (pure : ∀ i, (f i).Pure) (sep : ∀ i j, Heta (f i) (f j) ↔ i = j) (i j : Nat) :
    Relation.EqvGen R (f i) (f j) ↔ i = j := by
  refine ⟨fun h => (sep i j).mp (Heta.of_conversion step (pure i) (pure j) h), ?_⟩
  rintro rfl
  exact .refl _

theorem output_beta_eta (a : Code) (live : ∀ e, a.mem (Nat.pair e 0)) (i j : Nat) :
    Relation.EqvGen (One none) (output a i) (output a j) ↔ i = j :=
  conversion_iff (fun e => e) (out_pure a) (output_heta a live) i j

theorem output_beta (a : Code) (live : ∀ e, a.mem (Nat.pair e 0)) (i j : Nat) :
    Relation.EqvGen Beta (output a i) (output a j) ↔ i = j :=
  conversion_iff Beta.one (out_pure a) (output_heta a live) i j

theorem psi_beta_eta (a : Code) (live : ∀ e, a.mem (Nat.pair e 0)) (i j : Nat) :
    Relation.EqvGen (One none) (psi a ⬝ num i) (psi a ⬝ num j) ↔ i = j :=
  conversion_iff (fun e => e) (applied_pure a) (psi_heta a live) i j

theorem psi_beta_iff (a : Code) (live : ∀ e, a.mem (Nat.pair e 0)) (i j : Nat) :
    Relation.EqvGen Beta (psi a ⬝ num i) (psi a ⬝ num j) ↔ i = j :=
  conversion_iff Beta.one (applied_pure a) (psi_heta a live) i j

end Joint
