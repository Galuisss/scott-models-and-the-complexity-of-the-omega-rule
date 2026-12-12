import HOmega.GodelBasic

namespace HOmega.T

open Primrec Encodable

/-- Structural recursion with an environment changed when entering a binder.
    Recursive calls descend in the term code independently of the environment. -/
theorem primrec_fold {α σ : Type*} [Primcodable α] [Primcodable σ]
    (f : T → α → σ) {under : α → α} {a : α → σ} {v : α → ℕ → σ}
    {l : σ → σ} {ap : σ → σ → σ}
    (hu : Primrec under) (ha : Primrec a) (hv : Primrec₂ v)
    (hl : Primrec l) (hap : Primrec₂ ap)
    (ea : ∀ u, f .atom u = a u)
    (ev : ∀ i u, f (.var i) u = v u i)
    (el : ∀ p u, f (.lam p) u = l (f p (under u)))
    (eap : ∀ p q u, f (p ⬝ q) u = ap (f p u) (f q u)) : Primrec₂ f := by
  let children (x : T × α) : List (T × α) :=
    T.casesOn x.1 [] (fun _ => []) (fun p => [(p,under x.2)])
      (fun p q => [(p,x.2),(q,x.2)])
  have hc : Primrec children := by
    have cl : Primrec₂ (fun x : T × α => fun p : T => [(p,under x.2)]) :=
      Primrec₂.mk (list_cons.comp (snd.pair (hu.comp (snd.comp fst))) (const []))
    have ca : Primrec₂ (fun x : T × α => fun pq : T × T => [(pq.1,x.2),(pq.2,x.2)]) :=
      Primrec₂.mk (list_cons.comp ((fst.comp snd).pair (snd.comp fst))
        (list_cons.comp ((snd.comp snd).pair (snd.comp fst)) (const [])))
    exact primrec_cases fst (const []) (.const []) cl ca
  let col (i : ℕ) (y : (T × α) × List σ) : σ := y.2[i]?.getD (a y.1.2)
  have hcol (i : ℕ) : Primrec (col i) :=
    option_getD.comp (list_getElem?.comp snd (const i)) (ha.comp (snd.comp fst))
  let combine (x : T × α) (rs : List σ) : Option σ :=
    some (T.casesOn x.1 (a x.2) (v x.2)
      (fun _ => l (col 0 (x,rs))) (fun _ _ => ap (col 0 (x,rs)) (col 1 (x,rs))))
  have hg : Primrec₂ combine := by
    have ha' : Primrec (fun y : (T × α) × List σ => a y.1.2) := ha.comp (snd.comp fst)
    have hv' : Primrec₂ (fun y : (T × α) × List σ => v y.1.2) :=
      hv.comp₂ ((snd.comp fst).comp₂ .left) .right
    have hl' : Primrec₂ (fun y : (T × α) × List σ => fun _ : T => l (col 0 y)) :=
      (hl.comp (hcol 0)).comp₂ .left
    have hap' : Primrec₂ (fun y : (T × α) × List σ => fun _ : T × T =>
        ap (col 0 y) (col 1 y)) := (hap.comp (hcol 0) (hcol 1)).comp₂ .left
    exact Primrec₂.mk (option_some.comp (primrec_cases (fst.comp fst) ha' hv' hl' hap'))
  refine Primrec₂.mk (nat_omega_rec' (fun x : T × α => f x.1 x.2)
    (Primrec.encode.comp fst) hc hg ?_ ?_)
  · rintro ⟨x,u⟩ y hy
    cases x with
    | atom | var => cases hy
    | lam p =>
      rcases List.mem_singleton.mp hy with rfl
      exact encode_lt_lam _
    | app p q =>
      rcases List.mem_cons.mp hy with rfl|e
      · exact encode_lt_left _ _
      · rcases List.mem_singleton.mp e with rfl
        exact encode_lt_right _ _
  · rintro ⟨x,u⟩
    cases x <;> simp [children,combine,col,ea,ev,el,eap]

end HOmega.T
