import Scott
import HOmega.Beta

/-! Interpreting marked terms. At depth n the atom denotes the variable at
index n. The actual inputs are pure closed terms, so their translation
preserves every constructor and de Bruijn index. -/

namespace Joint
open HOmega
universe u

def trAt (n : ℕ) : T → Scott.T
  | .atom => .var n
  | .var i => .var i
  | .lam b => .lam (trAt (n+1) b)
  | .app p q => .app (trAt n p) (trAt n q)

def toScott := trAt 0

private theorem tr_closed {t : T} {n : ℕ} (hc : t.Scoped n) (hp : t.Pure) :
    (trAt n t).Scoped n := by
  induction t generalizing n with
  | atom => contradiction
  | var => exact hc
  | app _ _ l r => exact ⟨l hc.1 hp.1, r hc.2 hp.2⟩
  | lam _ ih => exact ih (n := n+1) hc hp

theorem toScott_closed {t : T} (h : t.Ground) : (toScott t).Closed :=
  tr_closed h.1 h.2

theorem tr_pure {t : T} (h : t.Pure) (n m : ℕ) : trAt n t = trAt m t := by
  induction t generalizing n m with
  | atom => contradiction
  | var => rfl
  | app _ _ l r => rw [trAt, trAt, l h.1 n m, r h.2 n m]
  | lam _ ih => exact congrArg Scott.T.lam (ih h _ _)

theorem tr_ren (t : T) (n : ℕ) (r : ℕ → ℕ) :
    trAt (r n) (t.ren r) = (trAt n t).ren r := by
  induction t generalizing n r with
  | atom | var => rfl
  | app _ _ l h => exact congrArg₂ Scott.T.app (l n r) (h n r)
  | lam t ih =>
    have eq : upRen r = Scott.upRen r := by funext i; cases i <;> rfl
    simp only [trAt, T.ren_lam, Scott.T.ren_lam]
    rw [← eq]
    exact congrArg Scott.T.lam (ih (n+1) (upRen r))

theorem tr_sub (t : T) (n m : ℕ) (s : ℕ → T) (w : ℕ → Scott.T)
    (ha : w n = .var m) (h : ∀ i, trAt m (s i) = w i) :
    trAt m (t.sub s) = (trAt n t).sub w := by
  induction t generalizing n m s w with
  | atom => exact ha.symm
  | var i => exact h i
  | app _ _ l r => exact congrArg₂ Scott.T.app (l n m s w ha h) (r n m s w ha h)
  | lam _ ih =>
    refine congrArg Scott.T.lam (ih (n+1) (m+1) (up s) (Scott.up w) ?_ ?_)
    · rw [Scott.up_succ, ha]; rfl
    · intro i
      cases i with
      | zero => rfl
      | succ i =>
        rw [up_succ, Scott.up_succ, ← h i]
        exact tr_ren (s i) m Nat.succ

theorem tr_inst (b x : T) (n : ℕ) :
    trAt n (b.inst x) = (trAt (n+1) b).inst (trAt n x) :=
  tr_sub b (n+1) n (ext x T.var) (Scott.ext (trAt n x) Scott.T.var)
    rfl (by intro i; cases i <;> rfl)

theorem tr_beta {s t : T} (h : Beta s t) (n : ℕ) : Scott.Red (trAt n s) (trAt n t) := by
  induction h generalizing n with
  | root => rw [tr_inst]; exact Scott.Red.beta _ _
  | lam _ ih => exact (ih (n+1)).lam
  | left _ ih => exact (ih n).left _
  | right _ ih => exact (ih n).right _

theorem toScott_red {s t : T} (h : BetaRed s t) : Scott.Red (toScott s) (toScott t) := by
  induction h with
  | refl => exact .refl
  | step e _ ih => exact (tr_beta e 0).trans ih

variable {D : Type u} [CompletePartialOrder D] (M : Scott.Model D) (z : D)

def val (t : T) : D := M.eval (toScott t) (fun _ => z)

theorem val_app (t s : T) : val M z (t ⬝ s) = M.app (val M z t) (val M z s) := rfl

theorem val_atom : val M z .atom = z := rfl

theorem sc_val (t : T) : ScottContinuous (fun z => val M z t) :=
  (Scott.sc_env (f := fun z : D => fun _ => z) (fun _ => ScottContinuous.id)).comp
    (M.sc_eval (toScott t))

theorem val_pure {t : T} (h : t.Ground) : val M z t = M.den (toScott t) :=
  M.eval_closed (toScott_closed h) _

theorem val_minimum {t : T} (h : t.Ground) :
    M.den Scott.Witness.head ≤ val M z t := by
  rw [val_pure M z h, ← Scott.Witness.den_U]
  exact Scott.Witness.minimum M (toScott_closed h)

theorem sound {s t : T} (h : BetaRed s t) : val M z s = val M z t :=
  M.eval_red (toScott_red h) _

private theorem env_eq {t : T} {i n m : ℕ} (ht : t.Scoped i) {ρ τ : ℕ → D}
    (he : ρ n = τ m) (h : ∀ j, j < i → ρ j = τ j) :
    M.eval (trAt n t) ρ = M.eval (trAt m t) τ := by
  induction t generalizing i n m ρ τ with
  | atom => exact he
  | var j => exact h j ht
  | app _ _ ih ik => exact congrArg₂ M.app (ih ht.1 he h) (ik ht.2 he h)
  | lam _ ih =>
    apply M.lam_eq
    intro x
    refine ih (i := i+1) (n := n+1) (m := m+1) ht he ?_
    intro j hj
    cases j with
    | zero => rfl
    | succ j => exact h j (Nat.lt_of_succ_lt_succ hj)

theorem val_lift {t : T} (ht : t.Closed) (n : ℕ) (ρ : ℕ → D) (h : ρ n = z) :
    M.eval (trAt n t) ρ = val M z t :=
  env_eq M (n := n) (m := 0) ht h (by intro j hj; omega)

private theorem eval_fill {t s : T} {i n : ℕ} (ht : t.Scoped i) (hs : s.Closed)
    {ρ τ : ℕ → D} (he : ρ n = z) (ha : τ n = val M z s) (h : ∀ j, j < i → ρ j = τ j) :
    M.eval (trAt n (t.fill s)) ρ = M.eval (trAt n t) τ := by
  induction t generalizing i n ρ τ with
  | atom => exact (val_lift M z hs n ρ he).trans ha.symm
  | var j => exact h j ht
  | app _ _ ih ik => exact congrArg₂ M.app (ih ht.1 he ha h) (ik ht.2 he ha h)
  | lam _ ih =>
    apply M.lam_eq
    intro x
    refine ih (i := i+1) (n := n+1) ht he ha ?_
    intro j hj
    cases j with
    | zero => rfl
    | succ j => exact h j (Nat.lt_of_succ_lt_succ hj)

theorem val_fill {t s : T} (ht : t.Closed) (hs : s.Closed) :
    val M z (t.fill s) = val M (val M z s) t :=
  eval_fill M z (n := 0) ht hs rfl rfl (by intro j hj; omega)

end Joint
