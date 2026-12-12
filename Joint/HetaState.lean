import Joint.HetaLayers
import Joint.Kernel
import HOmega.Bohm

/-!
# Separation by distinct kernels

A program supplies a closed normal kernel, a node, and the right branch
equation at that node. Only the counter and clock vary along the right path.
-/

namespace Joint.Heta

open HOmega HOmega.Encoding HOmega.T

structure Program extends Label where
  node : Nat
  distinct : w ≠ delta
  unfoldRight : ∀ {x : T}, x.Closed → ∀ j n : Nat, ∃ l : T, l.Closed ∧
    BetaRed (runAt (b.fill x) j node n) (branch l (runAt x (j+1) node (n+1)))

variable {c : System} {x y : T} {p q : Program}

def Program.state (p : Program) (j : Nat) := runAt (p.w ⬝ p.w) j p.node 0

private def path (x : T) (s j n : Nat) := runAt x (j+n) s n ⬝ test n n

private theorem path_advance (p : Program) (hx : x.Closed) (j : Nat)
    (h : Pivot c x (p.b.fill x)) : Productive c (path x p.node j) := by
  intro n
  obtain ⟨l, hl, e⟩ := p.unfoldRight hx (j+n) n
  have nums (i : Nat) : Ready (num i) := ⟨num_ground i, num_nf i⟩
  have z := (((h.add gamma_ready).add (tick_ready (j+n))).add (nums p.node)).add (nums n)
  have t : (runAt x (j+n+1) p.node (n+1)).Closed :=
    ((((hx.app gamma_closed).app (tick_closed _)).app (num_closed _)).app (num_closed _))
  have k := (e.left (test n n)).trans (Bohm.branch_app _ hl t)
  rw [test_shift] at k
  exact ⟨_, l, z.extend (x := test n n) (fun a => test_fixed a), .beta k⟩

private theorem path_plain (p : Program) (j : Nat) :
    Productive plain (path (p.w ⬝ p.w) p.node j) :=
  path_advance p (p.ready.1.closed.app p.ready.1.closed) j (.self p.ready p.step)

private theorem path_marked (p : Program) (j : Nat) :
    Productive p.system (path atom p.node j) := by
  apply path_advance p (show atom.Closed from trivial) j
  have id (b : T) : b.fill atom = b := by induction b <;> simp [*]
  rw [id]
  exact .marked p.toLabel

private theorem path_erase (p : Program) (j n : Nat) :
    (path atom p.node j n).fill p.system.mark = path (p.w ⬝ p.w) p.node j n := by
  simp only [path, runAt, fill_app, fill_atom, gamma_pure.fill,
    (tick_pure _).fill, (num_pure _).fill, (test_pure _ _).fill]
  rfl

private theorem path_impure (p : Program) (j n : Nat) : ¬(path atom p.node j n).Pure :=
  fun h => h.1.1.1.1.1

private theorem ne_head (p : Program) (h : ∀ b, x ≠ .lam b) : p.w ≠ x := by
  obtain ⟨b, e⟩ := p.abs
  exact fun a => h b (a.symm.trans e)

private theorem pull_app {u v : T} (h : x.fill p.system.mark = u ⬝ v) (a : p.w ≠ u) :
    ∃ l r, x = l ⬝ r ∧ l.fill p.system.mark = u ∧ r.fill p.system.mark = v := by
  cases x with
  | atom => exact (a (T.app.inj h).1).elim
  | app l r => exact ⟨l, r, rfl, T.app.inj h⟩
  | lam | var => contradiction

private theorem pull_var {i : Nat} (h : x.fill p.system.mark = var i) : x = var i := by
  cases x with
  | var => exact h
  | atom | lam | app => contradiction

private theorem pull_test {i n : Nat} (h : x.fill p.system.mark = test i n) :
    x = test i n := by
  induction n generalizing x with
  | zero => exact pull_var h
  | succ n ih =>
    obtain ⟨l, r, rfl, a, b⟩ := pull_app h (ne_head p (test_head _ _))
    have nf : NF delta := Safe.nf (by simp [delta, Safe, neutral, etaFree])
    have pure := unmark_target (l := []) p.ready.1 p.ready.2 p.abs nf p.distinct (by simp) b
    rw [pure.fill] at b
    rw [ih a, b]
    rfl

private theorem pull_frame {n : Nat} {l r : T} (h : x.fill p.system.mark = frame n l r) :
    ∃ l' r', x = frame n l' r' ∧ r'.fill p.system.mark = r := by
  cases x with
  | atom | var | app => contradiction
  | lam x =>
    obtain ⟨f, z, rfl, a, b⟩ := pull_app (T.lam.inj h) (ne_head p (by intro; nofun))
    obtain ⟨v, l', rfl, hv, _⟩ := pull_app a (ne_head p (by intro; nofun))
    obtain ⟨u, r', rfl, hu, hr⟩ := pull_app b (ne_head p (test_head _ _))
    rw [pull_var hv, pull_test hu]
    exact ⟨l', r', rfl, hr⟩

/-- A layer of the other program is clear after any choice of markers
erasing to it. Its core can contain only the other kernel's redex and Ω. -/
private theorem layer_clear {n j : Nat} (ne : p.w ≠ q.w)
    (a : Layer (path (q.w ⬝ q.w) q.node j) n (x.fill p.system.mark)) : Clear n x := by
  generalize h : x.fill p.system.mark = y at a
  induction a generalizing x with
  | base n =>
    obtain ⟨l, r, rfl, e, g⟩ := pull_app h (ne_head p (by intro; nofun))
    rw [pull_test g]
    have ready : ∀ u ∈ [gamma, tick (j+n), num q.node, num n], NF u := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨gamma_nf, tick_nf _, num_nf _, num_nf _⟩
    exact .pure ⟨unmark_target p.ready.1 p.ready.2 p.abs q.ready.2 ne ready e, test_pure _ _⟩
  | next _ _ ih =>
    obtain ⟨l', _, rfl, e⟩ := pull_frame h
    exact .next l' (ih e)

/-- The marked program cannot reach a clear layer, whereas its hypothetical
common reduct with a distinct program would have to reach one. -/
theorem Program.separate (ne : p.w ≠ q.w) (j k : Nat) :
    ¬ Heta (p.state j) (q.state k) := by
  intro h
  have e : Heta (path (p.w ⬝ p.w) p.node j 0) (path (q.w ⬝ q.w) q.node k 0) :=
    .app h (.refl (test_pure 0 0))
  obtain ⟨_, u, v⟩ := e.meet
  obtain ⟨_, g, a⟩ := (path_plain q k).cofinal v
  have f := u.trans g
  rw [← path_erase] at f
  obtain ⟨m, t, hm⟩ := p.toLabel.lift f
  rw [← hm] at a
  have d := layer_clear ne a
  obtain ⟨_, b, w⟩ := (path_marked p j).cofinal t
  exact (d.forward b).disjoint (path_marked p j) (path_impure p j) w

end Joint.Heta
