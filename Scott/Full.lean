module

public import Scott.Minimum

@[expose] public section

/-! From representability of every continuous self-map to a continuous
abstraction operator. The carrier initially has only a partial order. -/

namespace Scott

open Set Witness
open scoped Classical

universe u

/-- The variable, application, beta and abstraction clauses of an environment model.
The last clause says that every continuous self-map is represented by application.
No topology or order on the interpretation of terms is assumed. -/
structure Full (D : Type u) [PartialOrder D] where
  ap : D → D → D
  cont : ScottContinuous (fun w : D × D => ap w.1 w.2)
  val : T → (ℕ → D) → D
  var : ∀ i ρ, val (.var i) ρ = ρ i
  act : ∀ t u ρ, val (t ⬝ₜ u) ρ = ap (val t ρ) (val u ρ)
  beta : ∀ b ρ x, ap (val (.lam b) ρ) x = val b (push x ρ)
  xi : ∀ b c ρ σ, (∀ x, val b (push x ρ) = val c (push x σ)) →
    val (.lam b) ρ = val (.lam c) σ
  onto : ∀ f : SC D D, ∃ x, ∀ y, ap x y = f.val y

namespace Full

variable {D : Type u} [PartialOrder D] (N : Full D)

theorem sc_right (x : D) : ScottContinuous (N.ap x) :=
  ((ScottContinuous.const x).prodMk ScottContinuous.id).comp N.cont

theorem sc_left (y : D) : ScottContinuous (fun x => N.ap x y) :=
  (ScottContinuous.id.prodMk (ScottContinuous.const y)).comp N.cont

def F (x : D) : SC D D := ⟨N.ap x, N.sc_right x⟩

theorem contF : ScottContinuous N.F := SC.of_eval N.sc_left

noncomputable def env : ℕ → D := fun _ => (N.onto ⟨id, ScottContinuous.id⟩).choose

/-- The canonical representative of a row, defined by eta expansion. -/
noncomputable def G (f : SC D D) : D :=
  N.ap (N.val eta N.env) (N.onto f).choose

theorem G_spec (f : SC D D) (b : T) (ρ : ℕ → D)
    (h : ∀ y, N.val b (push y ρ) = f.val y) :
    N.G f = N.val (.lam b) ρ := by
  rw [G, eta, N.beta]
  apply N.xi
  intro y
  rw [N.act, N.var, N.var, push_succ, push_zero, push_zero, h]
  exact (N.onto f).choose_spec _

@[simp] theorem FG (f : SC D D) : N.F (N.G f) = f := by
  apply Subtype.ext
  funext y
  change N.ap (N.G f) y = _
  rw [G, eta, N.beta, N.beta, N.act, N.var, N.var, push_succ, push_zero, push_zero]
  exact (N.onto f).choose_spec _

theorem normalize (x : D) : N.G (N.F x) = N.ap (N.val eta N.env) x := by
  rw [eta, N.beta]
  apply N.G_spec
  intro y
  rw [N.act, N.var, N.var]
  rfl

include N in
theorem fixed (f : SC D D) : ∃ x, f.val x = x := by
  have h : ScottContinuous (fun t => f.val (N.ap t t)) :=
    ((ScottContinuous.id.prodMk ScottContinuous.id).comp N.cont).comp f.property
  obtain ⟨x, hx⟩ := N.onto ⟨_, h⟩
  exact ⟨_, (hx x).symm⟩

private def pairBody : T := .var 0 ⬝ₜ .var 2 ⬝ₜ .var 1
private def combine : T := .var 2 ⬝ₜ .lam pairBody

private theorem decode (h x y : D) :
    let w := N.val (.lam pairBody) (push y (push x (push h N.env)))
    N.ap w (N.val K N.env) = x ∧ N.ap w (N.val L N.env) = y := by
  simp only [pairBody, K, L, N.beta, N.act, N.var, push_succ, push_zero, and_self]

private noncomputable def gate (p : D) (f g : SC D D) (w : D) :=
  if N.ap w (N.val K N.env) ≤ p then f.val (N.ap w (N.val L N.env))
  else g.val (N.ap w (N.val L N.env))

private theorem gate_cont (p : D) (f g : SC D D) (h : f ≤ g) :
    ScottContinuous (N.gate p f g) := by
  let a := N.val K N.env
  let b := N.val L N.env
  intro s hn hd x hx
  have ha := N.sc_left a hn hd hx
  have hb := (N.sc_left b).monotone
  by_cases hp : N.ap x a ≤ p
  · have e : ∀ y ∈ s, N.gate p f g y = f.val (N.ap y b) :=
      fun _ hy => ite_eq_left ((ha.1 (mem_image_of_mem _ hy)).trans hp)
    rw [Set.image_congr e, show N.gate p f g x = f.val (N.ap x b) from ite_eq_left hp]
    exact ((N.sc_left b).comp f.property) hn hd hx
  · rw [show N.gate p f g x = g.val (N.ap x b) from ite_eq_right hp]
    have hex : ∃ y ∈ s, ¬ N.ap y a ≤ p := by
      by_contra! he
      exact hp (ha.2 (by rintro _ ⟨t, ht, rfl⟩; exact he t ht))
    constructor
    · rintro _ ⟨y, hy, rfl⟩
      have hh := g.property.monotone (hb (hx.1 hy))
      unfold gate
      split
      · exact (h _).trans hh
      · exact hh
    · intro d hbd
      obtain ⟨y, hy, hpy⟩ := hex
      apply (((N.sc_left b).comp g.property) hn hd hx).2
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨v, hv, hyv, hzv⟩ := hd _ hy _ hz
      have hvp : ¬ N.ap v a ≤ p := fun e => hpy (((N.sc_left a).monotone hyv).trans e)
      have hbv := hbd (mem_image_of_mem (N.gate p f g) hv)
      rw [gate, ite_eq_right hvp] at hbv
      exact (g.property.monotone (hb hzv)).trans hbv

theorem monoG : Monotone N.G := by
  intro f g h
  by_cases he : ∃ p q : D, p < q
  · obtain ⟨p, q, hpq⟩ := he
    obtain ⟨r, hr⟩ := N.onto ⟨_, N.gate_cont p f g h⟩
    let ρ := push r N.env
    have ef : N.G f = N.val (.lam combine) (push p ρ) := by
      apply N.G_spec
      intro y
      rw [combine, N.act, N.var, show push y (push p ρ) 2 = r from rfl, hr]
      simp only [gate, ρ, (N.decode r p y).1, (N.decode r p y).2, le_refl, ite_true]
    have eg : N.G g = N.val (.lam combine) (push q ρ) := by
      apply N.G_spec
      intro y
      rw [combine, N.act, N.var, show push y (push q ρ) 2 = r from rfl, hr]
      simp only [gate, ρ, (N.decode r q y).1, (N.decode r q y).2, hpq.not_ge, ite_false]
    rw [ef, eg, ← N.beta (.lam combine) ρ p, ← N.beta (.lam combine) ρ q]
    exact (N.sc_right _).monotone hpq.le
  · have eq : f = g := by
      apply Subtype.ext
      funext x
      by_contra hn
      exact he ⟨_, _, lt_of_le_of_ne (h x) hn⟩
    exact (congrArg N.G eq).le

noncomputable def reprOrder : ReprOrder D where
  app := N.ap
  mono := fun {a b c d} hab hcd => N.cont.monotone
    (show (a,c) ≤ (b,d) from ⟨hab,hcd⟩)
  lam := N.G
  lam_mono := N.monoG
  beta := fun f x => congrArg (fun k : SC D D => k.val x) (N.FG f)
  fixed := N.fixed

/-- A partial order admitting all directed joins, with no choice of bottom. -/
def HasDirectedJoins (X : Type u) [PartialOrder X] :=
  ∀ s : Set X, s.Nonempty → DirectedOn (· ≤ ·) s → ∃ x, IsLUB s x

include N in
theorem hasBottom : ∃ b : D, ∀ x, b ≤ x := N.reprOrder.hasBottom

/-- A represented application forces a least point and hence supplies the missing empty join. -/
@[instance_reducible] noncomputable def pointed (d : HasDirectedJoins D) : CompletePartialOrder D := by
  have ex (s : Set D) (hd : DirectedOn (· ≤ ·) s) : ∃ x, IsLUB s x := by
    by_cases he : s.Nonempty
    · exact d s he hd
    rw [not_nonempty_iff_eq_empty.mp he]
    obtain ⟨b, hb⟩ := N.hasBottom
    exact ⟨b, isLUB_empty_iff.mpr hb⟩
  letI : SupSet D := ⟨fun s =>
    if h : DirectedOn (· ≤ ·) s then (ex s h).choose else N.env 0⟩
  apply CompletePartialOrder.ofLubOfDirected
  intro s hd
  change IsLUB s (if h : DirectedOn (· ≤ ·) s then (ex s h).choose else N.env 0)
  rw [dite_eq_left hd]
  exact (ex s hd).choose_spec

end Full

namespace Full
variable {D : Type u} [CompletePartialOrder D] (N : Full D)

theorem contG : ScottContinuous N.G := by
  intro s hn hd f hf
  have h' : DirectedOn (· ≤ ·) (N.G '' s) := hd.mono_comp N.monoG
  let x := sSup (N.G '' s)
  have hx : IsLUB (N.G '' s) x := h'.isLUB_sSup
  have fx : N.F x = f := by
    have he := N.contF (hn.image _) h' hx
    rw [image_image] at he
    simp only [FG, Set.image_id'] at he
    exact he.unique hf
  have hnrm : ScottContinuous (fun y => N.G (N.F y)) := by
    simp only [normalize]
    exact N.sc_right _
  have he := hnrm (hn.image _) h' hx
  simp only [image_image, fx] at he
  simp only [FG] at he
  exact he

noncomputable def model : Model D := ⟨N.F, N.G, N.contF, N.contG, N.FG⟩

theorem agrees (t : T) (ρ : ℕ → D) : N.val t ρ = N.model.eval t ρ := by
  induction t generalizing ρ with
  | var i => exact N.var _ _
  | app p q ih jh =>
    rw [N.act, ih, jh]
    rfl
  | lam b ih =>
    rw [N.model.eval_lam]
    exact (N.G_spec _ _ _ (fun x => ih (push x ρ))).symm

end Full

/-- The representability formulation also permits a dcpo without a designated bottom. -/
theorem Full.equation {X : Type u} [PartialOrder X] (N : Full X)
    (d : Full.HasDirectedJoins X) (ρ : ℕ → X) :
    N.val U ρ = N.val UI ρ := by
  let _ : CompletePartialOrder X := N.pointed d
  rw [N.agrees, N.agrees, N.model.eval_closed closed_U, N.model.eval_closed closed_UI,
    eq_UI N.model]

theorem Full.minimum {X : Type u} [PartialOrder X] (N : Full X)
    (d : Full.HasDirectedJoins X) (ρ : ℕ → X) {t : T} (ht : t.Closed) :
    N.val U ρ ≤ N.val t ρ := by
  let _ : CompletePartialOrder X := N.pointed d
  rw [N.agrees, N.agrees, N.model.eval_closed closed_U, N.model.eval_closed ht]
  exact Witness.minimum N.model ht

end Scott
