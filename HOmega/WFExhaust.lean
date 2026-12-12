import HOmega.Theory
import HOmega.EncodingTerms
import HOmega.Head

namespace HOmega

open Encoding

variable {p : T} {l : List T}

/-- Every closed pure term becomes unsolvable after finitely many Ω arguments. -/
def Exhaust := ∀ x : T, x.Ground → ∃ n, ¬ Sol (spine x (List.replicate n omegaT))

theorem Sol.headRun (h : Sol p) : HeadRun p [] := by
  obtain ⟨l,u,_,hu,e⟩ := h
  exact ((hu.2.bnf.headRun [] (by simp)).back e).of_spine.empty

private theorem no_omega_run (h : HeadRun p l)
    (e : p = omegaT ∨ p = delta ∧ ∃ r, l = delta :: r) : False := by
  induction h with
  | atom | var => simp [omegaT,delta] at e
  | push _ ih =>
    rcases e with e | ⟨e,_⟩
    · obtain ⟨rfl,rfl⟩ := T.app.inj e
      exact ih (.inr ⟨rfl,_,rfl⟩)
    · contradiction
  | pop _ ih =>
    rcases e with e | ⟨e,r,g⟩
    · contradiction
    · cases T.lam.inj e
      cases (List.cons.inj g).1
      exact ih (.inl rfl)
  | lam => simp [omegaT] at e

private def crush (p : T) := p.sub (fun _ => omegaT)

/-- Feed Ω to each binder passed without an argument in the original run.
    The variable reached at its end now leads to the loop Ω, whatever remains. -/
private theorem HeadRun.blocked (h : HeadRun p l) (hp : p.Pure) (hl : ∀ x ∈ l, x.Pure) :
    ∃ n, ∀ r, ¬HeadRun (crush p) (l.map crush ++ (List.replicate n omegaT ++ r)) := by
  induction h with
  | atom => contradiction
  | var => exact ⟨0,fun _ h => no_omega_run h (.inl rfl)⟩
  | @push p q l _ ih =>
    obtain ⟨n,k⟩ := ih hp.1 (List.forall_mem_cons.mpr ⟨hp.2,hl⟩)
    refine ⟨n,?_⟩
    intro r e
    unfold crush at e
    rw [T.sub_app] at e
    cases e with
    | push e => exact k r e
  | @pop b q l _ ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨n,k⟩ := ih (T.Pure.inst hp hl.1) hl.2
    refine ⟨n,?_⟩
    intro r e
    apply k r
    unfold crush at e ⊢
    rw [T.sub_lam,List.map_cons,List.cons_append] at e
    rw [T.sub_inst]
    cases e with
    | pop e => exact e
  | @lam b _ ih =>
    obtain ⟨n,k⟩ := ih hp hl
    refine ⟨n+1,?_⟩
    intro r e
    apply k r
    unfold crush at e ⊢
    rw [T.sub_lam,List.map_nil,List.nil_append,List.replicate_succ,List.cons_append] at e
    cases e with
    | pop e =>
      have es : (fun i => (up (fun _ => omegaT) i).sub (ext omegaT T.var)) =
          (fun _ => omegaT) := by
        funext i
        cases i with
        | zero => rfl
        | succ i => exact T.sub_ren omegaT Nat.succ (ext omegaT T.var) |>.trans (T.sub_id _)
      unfold T.inst at e
      rw [T.sub_sub,es] at e
      exact e

theorem exhaust : Exhaust := by
  intro x hx
  by_cases e : Sol x
  · obtain ⟨n,k⟩ := e.headRun.blocked hx.pure (by simp)
    refine ⟨n,fun g => k [] ?_⟩
    have h := g.headRun.of_spine
    simpa [crush,hx.closed.sub] using h
  · exact ⟨0,e⟩

end HOmega
