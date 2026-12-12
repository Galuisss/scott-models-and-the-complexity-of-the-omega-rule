import HOmega.Stream
import HOmega.Diamond

namespace HOmega

variable {d : Option T} {a b x y w : T} {f : Flow} {l : List T} {t : Nat}

theorem One.erase_delta (h : One d x y) (p : x.Pure) : One none x y := by
  induction h with
  | delta => contradiction
  | beta => exact .beta
  | eta => exact .eta
  | lam _ ih => exact .lam (ih p)
  | left _ ih => exact .left (ih p.1)
  | right _ ih => exact .right (ih p.2)

theorem Par.normal (h : Par d x y) (p : x.Pure) (n : NF x) : y = x := by
  cases h.red with
  | refl => rfl
  | step e _ => exact False.elim (n _ (e.erase_delta p))

/-- The only possible parallel change is the designated contraction. -/
structure Focus (d : Option T) (a b : T) : Prop where
  notLam : ∀ x, a ≠ .lam x
  step : One d a b
  only : ∀ {y}, Par d a y → y = a ∨ y = b

theorem Focus.atom (b : T) : Focus (some b) .atom b := by
  refine ⟨(by intro _ he; cases he), .delta rfl, ?_⟩
  intro y h
  cases h with
  | atom => exact .inl rfl
  | delta e => exact .inr (Option.some.inj e).symm

theorem Focus.self (n : NF w) (h : One none (w ⬝ w) b) :
    Focus none (w ⬝ w) b := by
  have aux {x y} (p : Par none x y) (nx : NF x) : y = x := by
    cases p.red with
    | refl => rfl
    | step e _ => exact False.elim (nx _ e)
  refine ⟨(by intro _ he; cases he), h, ?_⟩
  intro y g
  cases h with
  | left e | right e => exact False.elim (n _ e)
  | beta =>
    cases g with
    | app hp hq => left; rw [aux hp n, aux hq n]
    | beta hb hu =>
      right; rw [aux hb (fun _ u => n _ (.lam u)), aux hu n]

theorem Focus.extend (h : Focus d a b) (r : Ready x) : Focus d (a ⬝ x) (b ⬝ x) := by
  refine ⟨(by intro _ he; cases he), .left h.step, ?_⟩
  intro y e
  cases e with
  | beta => exact False.elim (h.notLam _ rfl)
  | app hp hq =>
    rw [hq.normal r.1.2 r.2]
    exact (h.only hp).imp (fun e => by rw [e]) (fun e => by rw [e])

theorem Focus.spine (h : Focus d a b) (r : ∀ u ∈ l, Ready u) :
    Focus d (spine a l) (spine b l) := by
  induction l generalizing a b with
  | nil => exact h
  | cons _ _ ih =>
    rw [List.forall_mem_cons] at r
    exact ih (h.extend r.1) r.2

/-- A single root contraction and the remainder of each input block. -/
structure Route (f : Flow) (d : Option T) (a b : T) : Prop where
  valid : Valid d
  focus : Focus d a b
  resume : ∀ k, Red d (spine (f.node b k) (f.block k)) (f.node a (k+1))

namespace Route

theorem hop (r : Route f d a b) (k : Nat) :
    Red d (spine (f.node a k) (f.block k)) (f.node a (k+1)) :=
  .step (((r.focus.spine (f.payload k)).spine (f.seg_ready _ _)).step) (r.resume k)

theorem forward (r : Route f d a b) (g : f.Good d a t x) (e : One d x y) :
    f.Good d a t y := by
  obtain ⟨k,m,v,h,z⟩ := g
  -- Enlarge the witness after choosing its actual node.
  let n := max m (f.b (k+1))
  have le : m ≤ n := Nat.le_max_left _ _
  have ku : f.b (k+1) ≤ n := Nat.le_max_right _ _
  have z' : Red d (spine x (seg f.A t n)) (spine (f.node a k) (seg f.A (f.b k) n)) := by
    rw [seg_split f.A v le,seg_split f.A h le,spine_append,spine_append]
    exact z.spine _
  have ee : One d (spine x (seg f.A t n)) (spine y (seg f.A t n)) := by
    generalize seg f.A t n = l
    clear z z'
    induction l generalizing x y with
    | nil => exact e
    | cons _ _ ih => exact ih e.left
  obtain ⟨w,p,q⟩ := z'.strip r.valid ee.par
  have s := (r.focus.spine (f.payload k)).spine (f.seg_ready (f.b k) n)
  rcases s.only p with rfl | rfl
  · exact ⟨k,n,Nat.le_trans v le,Nat.le_trans h le,q⟩
  · refine ⟨k+1,n,Nat.le_trans v le,ku,q.trans ?_⟩
    rw [seg_split f.A (Nat.le_of_lt (f.grows k)) ku,spine_append]
    exact (r.resume k).spine _

theorem preserve (r : Route f d a b) (g : f.Good d a t x) (e : Red d x y) :
    f.Good d a t y := by
  induction e with
  | refl => exact g
  | step h _ ih => exact ih (r.forward g h)

theorem cofinal (r : Route f d a b) (g : f.Good d a t x) :
    ∃ j, t ≤ f.b j ∧ Red d (spine x (seg f.A t (f.b j))) (f.node a j) := by
  obtain ⟨k,m,u,v,e⟩ := g
  have he : ∀ j, k ≤ j → Red d (spine (f.node a k) (seg f.A (f.b k) (f.b j))) (f.node a j) ∧
      f.b k ≤ f.b j := by
    intro j
    induction j with
    | zero =>
      intro hj
      have : k = 0 := by omega
      subst k; rw [seg_same]; exact ⟨.refl,Nat.le_refl _⟩
    | succ j ih =>
      intro hj
      by_cases eq : k = j+1
      · subst k; rw [seg_same]; exact ⟨.refl,Nat.le_refl _⟩
      obtain ⟨h,l⟩ := ih (by omega)
      have g' := Nat.le_of_lt (f.grows j)
      rw [seg_split f.A l g',spine_append]
      exact ⟨(h.spine _).trans (r.hop j),Nat.le_trans l g'⟩
  have lm := f.lower m
  have hk := Nat.le_trans (f.lower k) v
  refine ⟨m,Nat.le_trans u lm,?_⟩
  have h := (he m hk).1
  rw [seg_split f.A v lm,spine_append] at h
  rw [seg_split f.A u lm,spine_append]
  exact (e.spine _).trans h

end Route

theorem T.Pure.head_spine (h : (spine x l).Pure) : x.Pure := by
  induction l generalizing x with
  | nil => exact h
  | cons _ _ ih => exact (ih h).1

theorem T.Pure.spine (h : x.Pure) (hl : ∀ u ∈ l, u.Pure) : (spine x l).Pure := by
  induction l generalizing x with
  | nil => exact h
  | cons _ _ ih =>
    rw [List.forall_mem_cons] at hl
    exact ih ⟨h,hl.1⟩ hl.2

theorem Flow.Good.has_atom (h : f.Good d .atom t x) : ¬x.Pure := by
  obtain ⟨k,m,_,_,e⟩ := h
  intro hp
  have h := e.pure (hp.spine (f.seg_pure t m))
  exact T.Pure.head_spine (T.Pure.head_spine h)

end HOmega
