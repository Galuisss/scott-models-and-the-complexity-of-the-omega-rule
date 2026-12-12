import HOmega.EncodingTerms

namespace HOmega.Encoding

open T

variable {d : Option T} {p : T} {j k m n : Nat}

/-- Abstract the first m de Bruijn indices. -/
def lams : Nat → T → T
  | 0, p => p
  | m+1, p => lam (lams m p)

private theorem lams_succ (m : Nat) (p : T) : lams (m+1) p = lams m (lam p) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg lam ih

private theorem lams_scoped (h : p.Scoped (n+m)) : (lams m p).Scoped n := by
  induction m generalizing n with
  | zero => exact h
  | succ m ih =>
    apply ih (n := n+1)
    rwa [show n + 1 + m = n + (m+1) by omega]

private theorem lams_pure (m : Nat) (h : p.Pure) : (lams m p).Pure := by
  induction m <;> simp [lams, T.Pure, *]

private theorem lams_safe (m : Nat) (h : Safe p) (f : etaFree p) : Safe (lams m p) := by
  induction m with
  | zero => exact h
  | succ k ih =>
    refine ⟨ih, ?_⟩
    cases k
    · exact f
    · trivial

private def env : List T → Nat → T
  | [] => var
  | x :: xs => ext x (env xs)

private theorem env_get (l : List T) (i : Nat) (hi : i < l.length) :
    env l i = l[i] := by
  induction l generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)

private theorem env_range (l : List T) : (List.range l.length).map (env l) = l := by
  apply List.ext_getElem (by simp)
  intro i _ h
  rw [List.getElem_map, List.getElem_range]
  exact env_get l i h

private theorem inst_sub (p x : T) (s : Nat → T) :
    (p.sub (up s)).inst x = p.sub (ext x s) := by
  rw [inst, sub_sub]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ j => exact inst_ren_succ (s j) x

/-- β-reduction with the final actual argument replacing index zero. -/
private theorem lams_apply (l : List T) (p : T) :
    Red d (spine (lams l.length p) l.reverse) (p.sub (env l)) := by
  induction l generalizing p with
  | nil => simp [spine, lams, env]; exact .refl
  | cons x l ih =>
    rw [List.reverse_cons, List.length_cons, lams_succ, spine_append]
    apply ((ih (lam p)).left x).trans
    apply Red.beta.trans
    rw [inst_sub]
    exact .refl

/-- The selector λx₁ … xₘ z. z x₁ … xₘ. -/
def Y (m : Nat) :=
  lams (m+1) (spine (var 0) ((List.range m).reverse.map fun i => var (i+1)))

/-- The j-th projection in zero-based order. -/
def pick (m j : Nat) := lams m (var (m-1-j))

theorem pick_ground (hj : j < m) : (pick m j).Ground := by
  refine ⟨lams_scoped (p := var _) ?_, lams_pure _ trivial⟩
  change m - 1 - j < 0 + m
  omega

theorem pick_nf (m j : Nat) : NF (pick m j) :=
  Safe.nf (lams_safe _ trivial trivial)

private theorem vars_scoped (hp : p.Scoped (m+1)) (l : List Nat)
    (hl : ∀ i ∈ l, i < m) :
    (spine p (l.map fun i => var (i+1))).Scoped (m+1) := by
  induction l generalizing p with
  | nil => exact hp
  | cons i l ih =>
    rw [List.forall_mem_cons] at hl
    exact ih (p := p ⬝ var (i+1)) ⟨hp, Nat.succ_lt_succ hl.1⟩ hl.2

private theorem vars_pure (hp : p.Pure) (l : List Nat) :
    (spine p (l.map fun i => var (i+1))).Pure := by
  induction l generalizing p with
  | nil => exact hp
  | cons i _ ih => exact ih (p := p ⬝ var (i+1)) ⟨hp, trivial⟩

private theorem vars_safe (hp : Safe p) (hn : neutral p) (hf : etaFree p) (l : List Nat) :
    Safe (spine p (l.map fun i => var (i+1))) ∧
    etaFree (spine p (l.map fun i => var (i+1))) := by
  induction l generalizing p with
  | nil => exact ⟨hp, hf⟩
  | cons i _ ih =>
    apply ih (p := p ⬝ var (i+1)) ⟨hp, trivial, hn⟩ trivial
    simp [etaFree]

theorem Y_ground (m : Nat) : (Y m).Ground := by
  refine ⟨lams_scoped ?_, lams_pure _ (vars_pure (p := var 0) trivial _)⟩
  rw [Nat.zero_add]
  exact vars_scoped (p := var 0) (m := m) (Nat.zero_lt_succ _) _ (by simp)

theorem Y_nf (m : Nat) : NF (Y m) := by
  have h := vars_safe (p := var 0) trivial trivial trivial (List.range m).reverse
  exact Safe.nf (lams_safe _ h.1 h.2)

theorem Y_apply (l : List T) (z : T) :
    Red d (spine (Y l.length) (l ++ [z])) (spine z l) := by
  have h := lams_apply (d := d) (z :: l.reverse)
    (spine (var 0) ((List.range l.length).reverse.map fun i => var (i+1)))
  have e := env_range l.reverse
  rw [List.length_reverse] at e
  simp only [List.length_cons, List.length_reverse, List.reverse_cons, List.reverse_reverse,
    spine_sub, sub_var, env, ext_zero, List.map_map, Function.comp_def, ext_succ,
    List.map_reverse, e] at h
  simpa only [Y, List.map_reverse] using h

theorem pick_apply (l : List T) (hj : j < l.length) :
    Red d (spine (pick l.length j) l) l[j] := by
  have h := lams_apply (d := d) l.reverse (var (l.length - 1 - j))
  rw [List.length_reverse, List.reverse_reverse, sub_var, env_get _ _ (by simp; omega),
    List.getElem_reverse] at h
  simpa only [pick, show l.length - 1 - (l.length - 1 - j) = j by omega] using h

theorem select (hj : j < m) (u : T) :
    Red d
      (spine (Y m)
        ((List.replicate j omegaT ++ u :: List.replicate (m - 1 - j) I) ++ [pick m j]))
      u := by
  let l := List.replicate j omegaT ++ u :: List.replicate (m-1-j) I
  have hl : l.length = m := by simp [l]; omega
  have hj' : j < l.length := hl ▸ hj
  have h := (Y_apply (d := d) l (pick l.length j)).trans (pick_apply l hj')
  rw [hl, show l[j] = u by
    unfold l
    rw [List.getElem_append_right (by simp)]
    simp] at h
  exact h

def tail (m : Nat) : Nat → List T
  | 0 => [K]
  | k+1 => K' :: (List.replicate k I ++ pick m (m-1-k) :: tail m k)

def block (m : Nat) := Y m :: tail m m

theorem block_nonempty (m : Nat) : block m ≠ [] := by simp [block]

private theorem tail_ground (hk : k ≤ m) : ∀ u ∈ tail m k, u.Ground := by
  induction k with
  | zero => simpa [tail] using K_ground
  | succ k ih =>
    rw [tail, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_cons]
    refine ⟨K'_ground, ?_, pick_ground (by omega), ih (by omega)⟩
    intro u hu
    rw [(List.mem_replicate.mp hu).2]
    exact I_ground

private theorem tail_nf (m k : Nat) : ∀ u ∈ tail m k, NF u := by
  induction k with
  | zero => simpa [tail] using K_nf
  | succ k ih =>
    rw [tail, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_cons]
    refine ⟨K'_nf, ?_, pick_nf m _, ih⟩
    intro u hu
    rw [(List.mem_replicate.mp hu).2]
    exact I_nf

theorem block_ground (m : Nat) : ∀ u ∈ block m, u.Ground := by
  rw [block, List.forall_mem_cons]
  exact ⟨Y_ground _, tail_ground (Nat.le_refl _)⟩

theorem block_nf (m : Nat) : ∀ u ∈ block m, NF u := by
  rw [block, List.forall_mem_cons]
  exact ⟨Y_nf _, tail_nf _ _⟩

end HOmega.Encoding
