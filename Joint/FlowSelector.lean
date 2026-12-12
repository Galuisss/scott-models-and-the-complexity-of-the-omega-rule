import HOmega.Encoding

/-! # Pure β reductions of the selectors in a projection block -/

namespace Joint

open HOmega HOmega.Encoding HOmega.T

namespace Selector

private theorem last_lam (m : Nat) (p : T) : lams (m+1) p = lams m (lam p) := by
  induction m with
  | zero => rfl
  | succ _ ih => exact congrArg lam ih

/-- Applying simultaneous arguments in reverse de Bruijn order. -/
private theorem apply_many (l : List T) (p : T) :
    ∃ σ : Nat → T, (∀ i (hi : i < l.length), σ i = l[i]) ∧
      BetaRed (spine (lams l.length p) l.reverse) (p.sub σ) := by
  induction l generalizing p with
  | nil => exact ⟨var,by simp,by rw [sub_id]; exact .refl⟩
  | cons x l ih =>
    obtain ⟨σ,hσ,h⟩ := ih (lam p)
    refine ⟨ext x σ, ?_, ?_⟩
    · rintro (_|i) hi
      · rfl
      · exact hσ i (Nat.lt_of_succ_lt_succ hi)
    · rw [List.reverse_cons, List.length_cons, last_lam, spine_append]
      apply (h.left x).trans
      apply BetaRed.beta.trans
      have eq : (p.sub (up σ)).inst x = p.sub (ext x σ) := by
        rw [inst,sub_sub]
        congr 1
        funext i
        cases i with
        | zero => rfl
        | succ i => exact inst_ren_succ (σ i) x
      rw [← eq]
      exact .refl

private theorem tuple (l : List T) (z : T) :
    BetaRed (spine (Y l.length) (l ++ [z])) (spine z l) := by
  obtain ⟨σ,hσ,h⟩ := apply_many (z :: l.reverse)
    (spine (var 0) ((List.range l.length).reverse.map fun i => var (i+1)))
  have args : (List.range l.length).map (fun i => σ (i+1)) = l.reverse := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    rw [List.getElem_map,List.getElem_range]
    exact hσ _ (Nat.succ_lt_succ hi)
  have zero : σ 0 = z := hσ 0 (Nat.zero_lt_succ _)
  simp only [List.length_cons, List.length_reverse, List.reverse_cons, List.reverse_reverse,
    spine_sub, sub_var, zero, List.map_map, Function.comp_def, List.map_reverse, args] at h
  simpa only [Y, List.map_reverse] using h

private theorem project (l : List T) {j : Nat} (hj : j < l.length) :
    BetaRed (spine (pick l.length j) l) l[j] := by
  obtain ⟨σ,hσ,h⟩ := apply_many l.reverse (var (l.length-1-j))
  rw [List.length_reverse, List.reverse_reverse, sub_var, hσ _ (by simp; omega),
    List.getElem_reverse] at h
  simpa only [pick, show l.length - 1 - (l.length - 1 - j) = j by omega] using h

/-- The first `n` slots are filled with Ω. The projection ignores them. -/
theorem select_slot {m n : Nat} (hn : n < m) (u : T) :
    BetaRed (spine (budget m n ⬝ u) (List.replicate (m-1-n) I ++ [pick m n])) u := by
  let l := List.replicate n omegaT ++ u :: List.replicate (m-1-n) I
  have hl : l.length = m := by simp [l]; omega
  have hn' : n < l.length := hl ▸ hn
  have h := (tuple l (pick l.length n)).trans (project l hn')
  rw [hl, show l[n] = u by
    unfold l
    rw [List.getElem_append_right (by simp)]
    simp] at h
  unfold l at h
  rw [List.append_assoc, List.cons_append, spine_append] at h
  exact h

end Selector
end Joint
