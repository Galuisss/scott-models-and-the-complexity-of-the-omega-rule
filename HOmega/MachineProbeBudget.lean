import HOmega.MachineProbeTuple

namespace HOmega.Probe
open T Run

variable {p q r x y b u v : T} {i j k n : Nat} {l s : List T}

/-- Number of parallel reduction rounds, allowing idle rounds. -/
inductive Batch : Nat → T → T → Prop where
  | nil {p : T} : Batch 0 p p
  | step {n : Nat} {p q r : T} : Par none p q → Batch n q r → Batch (n+1) p r

theorem Batch.refl (p : T) (n : Nat) : Batch n p p := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .step (.refl _) ih

theorem Batch.red (e : Batch n p q) : Red none p q := by
  induction e with
  | nil => exact .refl
  | step h _ ih => exact h.red.trans ih

theorem budget (h : Red none p q) : ∃ n, Batch n p q := by
  induction h with
  | refl => exact ⟨_,.nil⟩
  | step h _ ih =>
    obtain ⟨_,e⟩ := ih
    exact ⟨_,.step h.par e⟩

/-- Diamond projection does not increase the number of rounds to a normal form. -/
theorem Batch.project (h : Batch n p q) (hn : NF q) (e : Red none p x) :
    Batch n x q := by
  induction h generalizing x with
  | nil =>
    cases e with
    | refl => exact .nil
    | step g _ => exact False.elim (hn _ g)
  | step a _ ih =>
    obtain ⟨_,u,v⟩ := e.strip valid_none a
    exact .step u (ih hn v)

theorem Head.par (h : Head i p) (e : Par none p q) : Head i q := h.red e.red

theorem Head.unren (h : Head i (p.ren Nat.succ)) : ∃ j, Head j p := by
  induction p generalizing i with
  | atom | lam =>
    simp only [ren_atom, ren_lam] at h
    cases h
  | var => exact ⟨_,.var⟩
  | app p q ih _ =>
    rw [ren_app] at h
    cases h with
    | app hp =>
      obtain ⟨j,hj⟩ := ih hp
      exact ⟨j,.app hj⟩

theorem Head.ren (h : Head i p) (f : Nat → Nat) : Head (f i) (p.ren f) := by
  induction h with
  | var => exact .var
  | app _ ih => exact .app ih

theorem Head.fill (h : Head i p) (x : T) : Head i (p.fill x) := by
  induction h with
  | var => exact .var
  | app _ ih => exact .app ih

theorem Head.fresh (h : Head i p) : Head (i+1) (fresh p) := .app (h.ren _)

theorem Head.to_var (h : Head i p) (e : Red none p (.var j)) : p = .var j := by
  cases h with
  | var =>
    cases e with
    | refl => rfl
    | step a _ => cases a
  | app a =>
    obtain ⟨_,_,eq,_⟩ := a.split e
    contradiction

/-- A head variable with any number of initial binders. -/
inductive Root : T → Prop where
  | head {i : Nat} {p : T} : Head i p → Root p
  | lam {b : T} : Root b → Root (.lam b)

theorem Root.lams (h : Root p) (n : Nat) : Root (lams n p) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact .lam ih

theorem Root.unfresh (h : Root (fresh p)) : ∃ i, Head i p := by
  cases h with
  | head h => cases h with | app r => exact r.unren

theorem Root.par (h : Root p) (e : Par none p q) : Root q := by
  induction h generalizing q with
  | head hp => exact .head (hp.par e)
  | lam h ih =>
    cases e with
    | lam f => exact .lam (ih f)
    | @eta p v f =>
      obtain ⟨_,hp⟩ := Root.unfresh (p := p) h
      exact .head (hp.par f)

theorem Batch.app_inv (e : Batch n (p ⬝ q) (x ⬝ y)) (h : Head i p) :
    Batch n p x ∧ Batch n q y := by
  induction n generalizing p q with
  | zero =>
    cases e
    exact ⟨.nil,.nil⟩
  | succ n ih =>
    cases e with
    | step a b =>
      cases a with
      | beta => cases h
      | app f g =>
        obtain ⟨a,b⟩ := ih b (h.par f)
        exact ⟨.step f a,.step g b⟩

theorem par_fresh (h : Par none p q) : Par none (fresh p) (fresh q) :=
  .app (h.ren valid_none _) .var

theorem Batch.toFresh (h : Batch n p q) : Batch n (fresh p) (fresh q) := by
  induction h with
  | nil => exact .nil
  | step h _ ih => exact .step (par_fresh h) ih

theorem Batch.body (e : Batch n (.lam p) x) (h : Head i x) :
    Batch n p (fresh x) := by
  induction n generalizing p with
  | zero =>
    cases e
    cases h
  | succ n ih =>
    cases e with
    | step a b =>
      cases a with
      | lam c => exact .step c (ih b)
      | eta c => exact (Batch.step c b).toFresh

theorem Batch.toPeel (e : Batch n (lams k p) x) (h : Head i x) :
    Batch n p (peel k x) := by
  induction k generalizing x i with
  | zero => exact e
  | succ k ih => exact ih (Batch.body e h) h.fresh

/-- For a variable-headed body, the last η-contraction to a variable is a
    separate round. All the arguments have already normalized by then. -/
theorem Batch.strict (e : Batch n (.lam p) (.var i)) (h : Root p) :
    ∃ r, n = r+1 ∧ Batch r p (fresh (.var i)) := by
  induction n generalizing p with
  | zero => cases e
  | succ n ih =>
    cases e with
    | step a b =>
      refine ⟨n,rfl,?_⟩
      cases a with
      | lam f =>
        obtain ⟨r,rfl,g⟩ := ih b (h.par f)
        exact .step f g
      | @eta q v f =>
        obtain ⟨j,hq⟩ := Root.unfresh (p := q) h
        have he := hq.to_var (f.red.trans b.red)
        subst q
        exact .refl _ _

end HOmega.Probe
