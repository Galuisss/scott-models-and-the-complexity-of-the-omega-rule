import HOmega.Stream

namespace HOmega

def Sol (p : T) := ∃ (l : List T) (u : T), (∀ q ∈ l, q.Ground) ∧ Ready u ∧ Red none (spine p l) u

/-- Closed equations of the least sensible theory satisfying the ω-rule. -/
inductive H : T → T → Prop where
  | red {p q : T} : p.Ground → Red none p q → H p q
  | uns {p q : T} : p.Ground → q.Ground → ¬Sol p → ¬Sol q → H p q
  | symm {p q} : H p q → H q p
  | trans {p q r} : H p q → H q r → H p r
  | ctx {p q c : T} : H p q → c.Closed → H (c.fill p) (c.fill q)
  | omega {p q : T} : p.Ground → q.Ground → (∀ x : T, x.Ground → H (p ⬝ x) (q ⬝ x)) → H p q

/-- Finite normal form conservativity, implied by the Morris ω-rule. -/
def Rigid : Prop := ∀ {p q : T}, H p q → NF q → Red none p q

variable {p q r u : T}

theorem H.refl (hp : p.Ground) : H p p := .red hp .refl

theorem H.ground (h : H p q) : p.Ground ∧ q.Ground := by
  induction h with
  | red a e => exact ⟨a, e.ground a⟩
  | uns a b | omega a b => exact ⟨a,b⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ⟨ih.1,ik.2⟩
  | ctx _ hc ih => exact ⟨hc.fill_ground ih.1,hc.fill_ground ih.2⟩

theorem H.left (h : H p q) (hu : u.Ground) : H (p ⬝ u) (q ⬝ u) := by
  simpa only [T.fill_app,T.fill_atom,hu.pure.fill] using
    h.ctx (c := .atom ⬝ u) ⟨trivial, hu.1⟩

theorem H.right (h : H p q) (hu : u.Ground) : H (u ⬝ p) (u ⬝ q) := by
  simpa only [T.fill_app,T.fill_atom,hu.pure.fill] using
    h.ctx (c := u ⬝ .atom) ⟨hu.1,trivial⟩

theorem H.app (h : H p q) (e : H u r) : H (p ⬝ u) (q ⬝ r) :=
  (h.left e.ground.1).trans (e.right h.ground.2)

theorem Sol.head (h : Sol (spine p l)) (hl : ∀ u ∈ l, u.Ground) : Sol p := by
  obtain ⟨r,y,g,hy,e⟩ := h
  refine ⟨l ++ r,y,?_,hy,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact hl _ h
    · exact g _ h
  · rwa [spine_append]

theorem Sol.back (h : Sol q) (e : Red none p q) : Sol p := by
  obtain ⟨r,y,g,hy,u⟩ := h
  exact ⟨r,y,g,hy,(e.spine _).trans u⟩

end HOmega
