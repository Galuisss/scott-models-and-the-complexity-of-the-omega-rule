import Joint.HetaMarker

/-!
# Reduction along the right branch

The free variable is applied to an extra Ω at each descent. Under the next
pair binder its de Bruijn index increases by one. A layer records the
resulting frame and leaves its left child unrestricted.
-/

namespace Joint.Heta

open HOmega HOmega.Encoding HOmega.T

variable {c : System} {p q r x y : T} {n : Nat}

theorem Parallel.split (e : Parallel c (p ⬝ q) y) (live : Live c (p ⬝ q))
    (head : ∀ b, p ≠ .lam b) :
    ∃ p' q', Parallel c p p' ∧ Parallel c q q' ∧ y = p' ⬝ q' := by
  cases e with
  | app a b => exact ⟨_, _, a, b, rfl⟩
  | beta => exact (head _ rfl).elim
  | collapse h => exact (h live).elim

/-- At a solvable source the designated step is the only possible parallel change. -/
structure Pivot (c : System) (p q : T) : Prop where
  head : ∀ b, p ≠ .lam b
  fire : Parallel c p q
  only : Live c p → ∀ {r}, Parallel c p r → r = p ∨ r = q

theorem Pivot.marked (m : Label) : Pivot m.system atom m.b := by
  refine ⟨by intro; nofun, .delta rfl, ?_⟩
  intro live r e
  cases e with
  | atom => exact .inl rfl
  | delta h => exact .inr (Option.some.inj h).symm
  | collapse h => exact (h live).elim

theorem Pivot.self (hp : Ready p) (e : One none (p ⬝ p) q) : Pivot c (p ⬝ p) q := by
  cases e with
  | left h | right h => exact (hp.2 _ h).elim
  | beta =>
    refine ⟨by intro; nofun, .beta (.refl _) (.refl _), ?_⟩
    intro live r e
    cases e with
    | app a b => left; rw [a.normal hp.1.pure hp.2, b.normal hp.1.pure hp.2]
    | beta a b =>
      right
      rw [a.normal hp.1.pure (fun _ e => hp.2 _ (.lam e)), b.normal hp.1.pure hp.2]
    | collapse h => exact (h live).elim

theorem Pivot.extend (h : Pivot c p q) (fix : ∀ {y}, Parallel c x y → y = x) :
    Pivot c (p ⬝ x) (q ⬝ x) := by
  refine ⟨by intro; nofun, .app h.fire (.refl _), ?_⟩
  intro live r e
  obtain ⟨_, _, a, b, rfl⟩ := e.split live h.head
  rw [fix b]
  exact (h.only live.left a).imp (congrArg (· ⬝ x)) (congrArg (· ⬝ x))

theorem Pivot.add (h : Pivot c p q) (hx : Ready x) : Pivot c (p ⬝ x) (q ⬝ x) :=
  h.extend fun e => e.normal hx.1.pure hx.2

/-- Free variable `i` with `n` copies of Ω. -/
def test (i : Nat) : Nat → T
  | 0 => var i
  | n+1 => test i n ⬝ omegaT

theorem test_pure (i n : Nat) : (test i n).Pure := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, omegaT_ground.pure⟩

theorem test_head (i n : Nat) : ∀ b, test i n ≠ .lam b := by
  cases n <;> intro <;> nofun

theorem test_run (i n : Nat) (l : List T) : HeadRun (test i n) l := by
  induction n generalizing l with
  | zero => exact .var
  | succ n ih => exact .push (ih _)

theorem test_shift (i n : Nat) : (test i n).ren Nat.succ = test (i+1) n := by
  induction n <;> simp [test, omegaT_ground.closed.ren, *]

private theorem omega_fixed (e : Parallel c omegaT y) : y = omegaT := by
  have nf : NF delta := Safe.nf (by simp [Safe, delta, neutral, etaFree])
  cases e with
  | collapse => rfl
  | app a b => rw [a.normal delta_ground.pure nf, b.normal delta_ground.pure nf]; rfl
  | beta a b =>
    rw [a.normal delta_ground.pure (fun _ e => nf _ (.lam e)), b.normal delta_ground.pure nf]
    rfl

theorem test_fixed {i : Nat} (e : Parallel c (test i n) y) : y = test i n := by
  induction n generalizing y with
  | zero => exact e.var_eq
  | succ n ih =>
    have h : Live c (test i (n+1)) := by
      rw [Live, (test_pure i (n+1)).fill]
      exact test_run _ _ _
    obtain ⟨_, _, a, b, rfl⟩ := e.split h (test_head i n)
    rw [ih a, omega_fixed b]
    rfl

def frame (n : Nat) (l r : T) := pair l (test (n+1) n ⬝ r)

theorem frame_live (c : System) (n : Nat) (l r : T) : Live c (frame n l r) :=
  HeadRun.lam (.push (.push .var))

theorem frame_step {l : T} (e : Parallel c (frame n l r) y) :
    ∃ l' r', y = frame n l' r' ∧ Parallel c r r' := by
  have h := frame_live c n l r
  rcases e.lam_cases h with ⟨_, k, rfl⟩ | ⟨_, eq, _⟩
  · obtain ⟨_, _, a, b, rfl⟩ := k.split h.body (by intro; nofun)
    obtain ⟨_, _, u, _, rfl⟩ := a.split h.body.left (by intro; nofun)
    have g : Live c (test (n+1) n ⬝ r) := by
      rw [Live, fill_app, (test_pure _ _).fill]
      exact .push (test_run _ _ _)
    obtain ⟨_, _, v, w, rfl⟩ := b.split g (test_head _ _)
    rw [u.var_eq, test_fixed v]
    exact ⟨_, _, rfl, w⟩
  · cases (T.app.inj eq).2

/-- After the designated contraction, expose one pair with a prescribed
next state on the right. -/
def Productive (c : System) (S : Nat → T) :=
  ∀ n, ∃ q l, Pivot c (S n) q ∧ Reduces c q (frame n l (S (n+1)))

inductive Layer (S : Nat → T) : Nat → T → Prop
  | base (n : Nat) : Layer S n (S n)
  | next {n : Nat} {r : T} (l : T) : Layer S (n+1) r → Layer S n (frame n l r)

variable {S : Nat → T}

private theorem Layer.resume (prod : Productive c S) (h : Layer S n p) (e : Parallel c p q) :
    ∃ r, Reduces c q r ∧ Layer S n r := by
  induction h generalizing q with
  | base n =>
    obtain ⟨b, l, a, g⟩ := prod n
    have live := a.fire.live_iff.mpr (g.live_iff.mpr (frame_live _ _ _ _))
    rcases a.only live e with rfl | rfl
    · exact ⟨_, .refl, .base n⟩
    · exact ⟨_, g, .next l (.base _)⟩
  | next _ _ ih =>
    obtain ⟨l', r', rfl, step⟩ := frame_step e
    obtain ⟨_, red, layer⟩ := ih step
    exact ⟨_, ((red.right _).right _).lam, .next l' layer⟩

/-- Every reduct of a state can be completed to a finite layer. -/
theorem Productive.cofinal (prod : Productive c S) (e : Reduces c (S n) q) :
    ∃ r, Reduces c q r ∧ Layer S n r := by
  suffices ∀ {x y}, Reduces c x y → ∀ {z}, Reduces c x z → Layer S n z →
      ∃ r, Reduces c y r ∧ Layer S n r from this e .refl (.base _)
  intro x y h
  induction h with
  | refl => exact fun k a => ⟨_, k, a⟩
  | step g _ ih =>
    intro z k a
    obtain ⟨_, b, f⟩ := k.strip g
    obtain ⟨_, u, v⟩ := a.resume prod b
    exact ih (f.trans u) v

/-- Below a finite sequence of right branches the entire remaining term is
free of markers. Left children may still contain markers. -/
inductive Clear : Nat → T → Prop
  | pure {n : Nat} {p : T} : p.Pure → Clear n p
  | next {n : Nat} {r : T} (l : T) : Clear (n+1) r → Clear n (frame n l r)

theorem Clear.step (h : Clear n p) (e : Parallel c p q) : Clear n q := by
  induction h generalizing q with
  | pure hp => exact .pure (e.pure hp)
  | next _ _ ih =>
    obtain ⟨l', _, rfl, step⟩ := frame_step e
    exact .next l' (ih step)

theorem Clear.forward (h : Clear n p) (e : Reduces c p q) : Clear n q := by
  induction e with
  | refl => exact h
  | step g _ ih => exact ih (h.step g)

theorem Layer.impure (h : Layer S n p) (bad : ∀ i, ¬(S i).Pure) : ¬p.Pure := by
  induction h with
  | base i => exact bad i
  | next _ _ ih => exact fun h => ih h.2.2

theorem Clear.disjoint (h : Clear n p) (prod : Productive c S) (bad : ∀ i, ¬(S i).Pure)
    (a : Layer S n p) : False := by
  induction h with
  | pure hp => exact a.impure bad hp
  | @next n r l _ ih =>
    generalize e : frame n l r = x at a
    cases a with
    | base =>
      obtain ⟨_, _, b, _⟩ := prod n
      exact b.head _ e.symm
    | next _ g =>
      cases (T.app.inj (T.app.inj (T.lam.inj e)).2).2
      exact ih g

end Joint.Heta
