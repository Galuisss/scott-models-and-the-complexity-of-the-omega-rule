module

public import Scott.Semantics
public import Scott.Terms

@[expose] public section

/-! A finite description of all idempotent lower bounds of closed terms. -/

namespace Scott.Witness
open Set

universe u
variable {D : Type u} [CompletePartialOrder D] (M : Model D)

theorem apply_I (x : D) : M.app (M.den I) x = x := by
  simp [I, Model.den]

theorem apply_K (x y : D) : M.app (M.app (M.den K) x) y = x := by
  simp [K, Model.den]

theorem apply_L (x y : D) : M.app (M.app (M.den L) x) y = y := by
  simp [L, Model.den]

theorem apply_dup (x y : D) :
    M.app (M.app (M.den dup) x) y = M.app (M.app x y) (M.app x y) := by
  simp [dup, Model.den]

theorem apply_eta (x : D) : M.app (M.den eta) x = M.G (M.F x) := by
  rw [Model.den, eta, Model.app_lam, Model.eval_lam]
  exact congrArg M.G (Subtype.ext rfl)

/-- The four tests replace a quantifier over the syntax of all closed terms. -/
structure Small (a : D) : Prop where
  idem : M.app a a = a
  ident : a ≤ M.den I
  fst : a ≤ M.den K
  eta : a ≤ M.den Witness.eta
  dup : a ≤ M.den Witness.dup

variable {M} {a : D}

theorem Small.below (ha : Small M a) (y : D) : M.app a y ≤ y ∧ M.app a y ≤ a := by
  refine ⟨(M.app_mono ha.ident le_rfl).trans (apply_I M y).le, ?_⟩
  have h : a ≤ M.app (M.den K) a := ha.idem.ge.trans (M.app_mono ha.fst le_rfl)
  exact (M.app_mono h le_rfl).trans (apply_K M a y).le

theorem Small.row (ha : Small M a) (y : D) : Small M (M.app a y) := by
  have h := (ha.below y).2
  refine ⟨?_, h.trans ha.ident, h.trans ha.fst, h.trans ha.eta, h.trans ha.dup⟩
  have h' := ha.idem.ge.trans (M.app_mono ha.dup le_rfl)
  exact le_antisymm
    ((M.app_mono (h.trans ha.ident) le_rfl).trans (apply_I M _).le)
    ((M.app_mono h' le_rfl).trans (apply_dup M _ _).le)

theorem Small.rep (ha : Small M a) : a ≤ M.G (M.F a) :=
  (ha.idem.ge.trans (M.app_mono ha.eta le_rfl)).trans (apply_eta M _).le

theorem Small.eval_le (ha : Small M a) (t : T) {ρ : ℕ → D} (hρ : ∀ i, a ≤ ρ i) :
    a ≤ M.eval t ρ := by
  induction t generalizing a ρ with
  | var i => exact hρ i
  | app t s ht hs => exact ha.idem.ge.trans (M.app_mono (ht ha hρ) (hs ha hρ))
  | lam t ih =>
    rw [Model.eval_lam]
    apply ha.rep.trans
    apply M.contG.monotone
    intro x
    apply ih (ha.row x) (ρ := push x ρ)
    intro i
    cases i with
    | zero => exact (ha.below x).1
    | succ i => exact (ha.below x).2.trans (hρ i)

theorem Small.closed_le (ha : Small M a) {t : T} (hc : t.Closed) : a ≤ M.den t := by
  rw [← M.eval_closed hc (fun _ => a)]
  exact ha.eval_le _ (fun _ => le_rfl)

variable (M)

/-- For any argument below both projections, R gives an idempotent lower bound. -/
theorem R_eq (z : D) :
    let r := M.app (M.den R) z
    r = M.app (M.app z (M.den I))
      (M.app (M.app z (M.den K))
        (M.app (M.app z (M.den eta)) (M.app (M.app z (M.den dup)) (M.app r r)))) := by
  let v := M.eval B (push z (fun _ => ⊥))
  have hv : M.app (M.den R) z = M.app v v := by
    unfold R Model.den
    rw [Model.app_lam, Model.eval_app]
  dsimp only
  rw [hv]
  conv =>
    lhs
    unfold v B
    rw [Model.app_lam]
    simp only [Model.eval_app, Model.eval_var, push_zero, push_succ, M.eval_closed closed_I,
      M.eval_closed closed_K, M.eval_closed closed_eta, M.eval_closed closed_dup]
  rfl

theorem R_small (z : D) (hk : z ≤ M.den K) (hl : z ≤ M.den L) :
    Small M (M.app (M.den R) z) := by
  have left (x y : D) : M.app (M.app z x) y ≤ x :=
    (M.app_mono (M.app_mono hk le_rfl) le_rfl).trans (apply_K M x y).le
  have right (x y : D) : M.app (M.app z x) y ≤ y :=
    (M.app_mono (M.app_mono hl le_rfl) le_rfl).trans (apply_L M x y).le
  have h₀ := R_eq M z
  have h₁ := h₀.le.trans (right _ _)
  have h₂ := h₁.trans (right _ _)
  have h₃ := h₂.trans (right _ _)
  have hi := h₀.le.trans (left _ _)
  exact ⟨le_antisymm ((M.app_mono hi le_rfl).trans (apply_I M _).le)
    (h₃.trans (right _ _)), hi, h₁.trans (left _ _), h₂.trans (left _ _), h₃.trans (left _ _)⟩

def core : Core M where
  A := {a | Small M a}
  ne := ⟨⊥, ⟨by
    have h : (⊥ : D) ≤ M.G ⟨fun _ => ⊥, ScottContinuous.const _⟩ := bot_le
    exact le_antisymm ((M.app_mono h le_rfl).trans (M.beta _ _).le) bot_le,
    bot_le, bot_le, bot_le, bot_le⟩⟩
  dirClosed := by
    intro s x hn hd hx h
    have hs (y : D) (hy : y ∈ s) : Small M y := h hy
    have eq : M.app x x = x := by
      have hl := (M.app_cont ScottContinuous.id ScottContinuous.id) hn hd hx
      apply hl.unique
      have he : (fun t => M.app t t) '' s = s :=
        Set.image_congr (g := id) (fun t ht => (hs t ht).idem) |>.trans (Set.image_id s)
      simp only [id_eq, he]; exact hx
    exact ⟨eq, hx.2 (fun y hy => (hs y hy).ident),
      hx.2 (fun y hy => (hs y hy).fst), hx.2 (fun y hy => (hs y hy).eta),
      hx.2 (fun y hy => (hs y hy).dup)⟩
  row := by
    intro a ha x
    change Small M a at ha
    refine ⟨⟨ha.row x, (ha.below x).2, (ha.below x).1⟩, ?_⟩
    intro t ht
    exact (Small.idem ht.1).ge.trans (M.app_mono ht.2.1 ht.2.2)
  eta := fun ha => Small.rep ha
  bounded := ⟨M.den I, fun _ ha => Small.ident ha⟩
  meetAll := by
    intro z h
    have hk := h (M.den K) (fun _ ha => Small.fst ha)
    have hl := h (M.den L) (fun _ ha => Small.closed_le ha closed_L)
    refine ⟨_, R_small M z hk hl, ?_⟩
    intro a ha haz
    exact (Small.idem ha).ge.trans (M.app_mono (Small.closed_le ha closed_R) haz)

end Scott.Witness
