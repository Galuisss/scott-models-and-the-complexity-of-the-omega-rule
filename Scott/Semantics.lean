module

public import Scott.Maps
public import Scott.SyntaxBeta

@[expose] public section

/-! Interpretation of raw de Bruijn terms, including open terms, using the full
Scott-continuous function space. -/

namespace Scott
open Set
universe u v

def push {D : Type u} (x : D) (ρ : ℕ → D) : ℕ → D
  | 0 => x
  | n + 1 => ρ n

@[simp] theorem push_zero {D : Type u} (x : D) (ρ : ℕ → D) : push x ρ 0 = x := rfl
@[simp] theorem push_succ {D : Type u} (x : D) (ρ : ℕ → D) (i : ℕ) :
    push x ρ (i + 1) = ρ i := rfl

variable {D : Type u} [CompletePartialOrder D]

theorem sc_env {X : Type v} [Preorder X] {f : X → ℕ → D}
    (h : ∀ n, ScottContinuous (fun x => f x n)) : ScottContinuous f := by
  intro s hn hd x hx
  apply isLUB_pi.mpr
  intro n
  rw [image_image]
  exact h n hn hd hx

theorem sc_var (i : ℕ) : ScottContinuous (fun ρ : ℕ → D => ρ i) :=
  fun _ _ _ _ h => isLUB_pi.mp h i

theorem sc_push (y : D) : ScottContinuous (push y) :=
  sc_env (by
    intro n
    cases n
    · exact ScottContinuous.const y
    · exact sc_var _)

theorem sc_env_arg (ρ : ℕ → D) : ScottContinuous (fun y => push y ρ) :=
  sc_env (by
    intro n
    cases n with
    | zero => exact ScottContinuous.id
    | succ n => exact ScottContinuous.const (ρ n))

namespace Model
variable (M : Model D)

def evalMap (M : Model D) : T → SC (ℕ → D) D
  | .var i => ⟨_, sc_var i⟩
  | .app t u =>
    let t' := M.evalMap t
    let u' := M.evalMap u
    ⟨_, M.app_cont t'.property u'.property⟩
  | .lam b =>
    let b' := M.evalMap b
    let body := fun (ρ : ℕ → D) =>
      (⟨fun y => b'.val (push y ρ), (sc_env_arg ρ).comp b'.property⟩ : SC D D)
    ⟨fun ρ => M.G (body ρ),
     (SC.of_eval (f := body) (fun y => (sc_push y).comp b'.property)).comp M.contG⟩

def eval (t : T) : (ℕ → D) → D := (M.evalMap t).val

theorem sc_eval (t : T) : ScottContinuous (M.eval t) := (M.evalMap t).property

/-- Value with the bottom environment. Closed terms have the same value in all environments. -/
def den (t : T) : D := M.eval t (fun _ => ⊥)

@[simp] theorem eval_var (i : ℕ) (ρ : ℕ → D) : M.eval (.var i) ρ = ρ i := rfl

@[simp] theorem eval_app (t u : T) (ρ : ℕ → D) :
    M.eval (t ⬝ₜ u) ρ = M.app (M.eval t ρ) (M.eval u ρ) := rfl

@[simp] theorem den_app (t u : T) :
    M.den (t ⬝ₜ u) = M.app (M.den t) (M.den u) := rfl

theorem eval_lam (b : T) (ρ : ℕ → D) :
    M.eval (.lam b) ρ =
      M.G ⟨fun x => M.eval b (push x ρ), (sc_env_arg ρ).comp (M.sc_eval b)⟩ := rfl

@[simp] theorem app_lam (b : T) (ρ : ℕ → D) (x : D) :
    M.app (M.eval (.lam b) ρ) x = M.eval b (push x ρ) := by
  rw [eval_lam, beta]

theorem lam_eq {s t : T} {ρ σ : ℕ → D}
    (h : ∀ x, M.eval s (push x ρ) = M.eval t (push x σ)) :
    M.eval (.lam s) ρ = M.eval (.lam t) σ := by
  rw [eval_lam, eval_lam]
  exact congrArg M.G (Subtype.ext (funext h))

theorem eval_scoped {t : T} {n : ℕ} (ht : t.Scoped n) {ρ σ : ℕ → D}
    (h : ∀ i, i < n → ρ i = σ i) : M.eval t ρ = M.eval t σ := by
  induction t generalizing ρ σ n with
  | var i => exact h i ht
  | app t u it iu => rw [eval_app, eval_app, it ht.1 h, iu ht.2 h]
  | lam b ih =>
    refine M.lam_eq (fun x => ih (n := n + 1) ht ?_)
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact h i (Nat.lt_of_succ_lt_succ hi)

theorem eval_closed {t : T} (ht : t.Closed) (ρ : ℕ → D) :
    M.eval t ρ = M.den t := M.eval_scoped ht (by simp)

theorem eval_ren (t : T) (f : ℕ → ℕ) (ρ : ℕ → D) :
    M.eval (t.ren f) ρ = M.eval t (ρ ∘ f) := by
  induction t generalizing f ρ with
  | var i => rfl
  | app _ _ it iu => rw [T.ren_app, eval_app, eval_app, it, iu]
  | lam b ih =>
    rw [T.ren_lam]
    apply M.lam_eq
    intro x
    rw [ih]
    congr 1
    funext i
    cases i <;> rfl

theorem eval_sub (t : T) (s : ℕ → T) (ρ : ℕ → D) :
    M.eval (t.sub s) ρ = M.eval t (fun i => M.eval (s i) ρ) := by
  induction t generalizing s ρ with
  | var i => rfl
  | app _ _ it iu => rw [T.sub_app, eval_app, eval_app, it, iu]
  | lam b ih =>
    rw [T.sub_lam]
    apply M.lam_eq
    intro x
    rw [ih]
    congr 1
    funext i
    cases i with
    | zero => rfl
    | succ i => rw [up_succ, eval_ren]; rfl

theorem eval_inst (b u : T) (ρ : ℕ → D) :
    M.eval (b.inst u) ρ = M.eval b (push (M.eval u ρ) ρ) := by
  rw [T.inst, eval_sub]
  congr 1
  funext i
  cases i <;> rfl

theorem eval_par {t u : T} (h : Par t u) (ρ : ℕ → D) :
    M.eval t ρ = M.eval u ρ := by
  induction h generalizing ρ with
  | var => rfl
  | lam _ ih => exact M.lam_eq (fun _ => ih _)
  | app _ _ it iu => rw [eval_app, eval_app, it, iu]
  | beta _ _ ib iu => rw [eval_app, app_lam, eval_inst, ib, iu]

theorem eval_red {t u : T} (h : Red t u) (ρ : ℕ → D) :
    M.eval t ρ = M.eval u ρ := by
  induction h with
  | refl => rfl
  | step e _ ih => exact (M.eval_par e ρ).trans ih

theorem den_red {t u : T} (h : Red t u) : M.den t = M.den u := M.eval_red h _

end Model
end Scott
