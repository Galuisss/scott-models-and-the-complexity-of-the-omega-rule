import HOmega.Machine

namespace HOmega

/-- Replacement hypotheses for one directional test on closed instances of a template. -/
structure Transfer (A : Nat → T) (Hit Obs : T → List T → Nat → Prop) (M N : T) : Prop where
  input : ∀ i, (A i).Ground
  push : ∀ {p q L t}, Obs p (q :: L) t → Obs (p ⬝ q) L t
  pop : ∀ {b q L t}, Obs (T.inst b q) L t → Obs (.lam b) (q :: L) t
  fetch : ∀ {p L t}, Obs p (L ++ [A t]) (t+1) → Obs p L t
  hit : ∀ {p : T} {L : List T} {t}, p.Closed → (∀ x ∈ L, x.Closed) →
    Hit (p.fill M) (L.map (·.fill M)) t → Obs (p.fill N) (L.map (·.fill N)) t
  hole : ∀ {L : List T} {t}, (∀ x ∈ L, x.Ground) → Obs M L t → Obs N L t

variable {A : Nat → T} {Hit Obs : T → List T → Nat → Prop}
variable {M N p : T} {L : List T} {t : Nat}

private theorem Transfer.expose (S : Transfer A Hit Obs M N)
    (hm : M.Ground) (hn : N.Ground) (hp : p.Closed) (hl : ∀ x ∈ L, x.Closed)
    (k : ∀ q : T, q ≠ .atom → q.Closed → q.fill M = p.fill M →
      Obs (q.fill N) (L.map (·.fill N)) t) : Obs (p.fill N) (L.map (·.fill N)) t := by
  by_cases e : p = .atom
  · subst p
    have ne : M ≠ .atom := by
      intro e
      subst M
      exact hm.pure
    have h := k M ne hm.closed (hm.pure.fill M)
    rw [hm.pure.fill] at h
    apply S.hole _ h
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact (hl _ hq).fill_ground hn
  · exact k p e hp rfl

/-- Each use of the hole on the machine's spine is handled after all later uses
    of the same hole in its pending arguments. -/
theorem Run.transfer (h : Run A Hit (p.fill M) (L.map (·.fill M)) t)
    (S : Transfer A Hit Obs M N) (hm : M.Ground) (hn : N.Ground)
    (hp : p.Closed) (hl : ∀ x ∈ L, x.Closed) :
    Obs (p.fill N) (L.map (·.fill N)) t := by
  generalize e : p.fill M = x, a : L.map (·.fill M) = K at h
  induction h generalizing p L with
  | hit hh =>
    subst_vars
    exact S.hit hp hl hh
  | @push u v l t _ ih =>
    apply S.expose hm hn hp hl
    intro q nq hq eq
    rw [e] at eq
    cases q with
    | atom => contradiction
    | var i => cases eq
    | lam b => cases eq
    | app b c =>
      obtain ⟨rfl,rfl⟩ := T.app.inj eq
      apply S.push
      exact ih (p := b) (L := c :: L) hq.left
        (List.forall_mem_cons.mpr ⟨hq.right,hl⟩) rfl (by simp [a])
  | @pop b u l t _ ih =>
    cases L with
    | nil => cases a
    | cons v L =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj a
      rw [List.forall_mem_cons] at hl
      apply S.expose hm hn hp (List.forall_mem_cons.mpr hl)
      intro q nq hq eq
      rw [e] at eq
      cases q with
      | atom => contradiction
      | var i => cases eq
      | app b c => cases eq
      | lam c =>
        cases T.lam.inj eq
        apply S.pop
        rw [← T.fill_inst _ _ hn.closed]
        exact ih (p := c.inst v) (L := L) (T.Scoped.inst hq hl.1)
          hl.2 (T.fill_inst _ _ hm.closed) rfl
  | @fetch u l t _ ih =>
    have hh : ∀ x ∈ L ++ [A t], x.Closed := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hl _ hx
      · rw [List.mem_singleton.mp hx]
        exact (S.input t).closed
    apply S.fetch
    have hh' := ih (p := p) (L := L ++ [A t]) hp hh e
      (by simp [a, (S.input t).pure.fill])
    simpa only [List.map_append, List.map_cons, List.map_nil, (S.input t).pure.fill] using hh'

end HOmega
