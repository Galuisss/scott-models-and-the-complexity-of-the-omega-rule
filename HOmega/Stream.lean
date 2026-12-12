import HOmega.Common

namespace HOmega

/-- A closed, pure, fully normal term. -/
def Ready (x : T) := x.Ground ∧ NF x

def seg (A : Nat → T) (i : Nat) : Nat → List T
  | 0 => []
  | n+1 => if i ≤ n then seg A i n ++ [A n] else []

variable {A : Nat → T} {i j k : Nat}

theorem seg_empty (A : Nat → T) (h : j ≤ i) : seg A i j = [] := by
  cases j with
  | zero => rfl
  | succ j => simp [seg, show ¬i ≤ j by omega]

@[simp] theorem seg_same (A : Nat → T) (i : Nat) : seg A i i = [] :=
  seg_empty A (Nat.le_refl _)

theorem seg_add (A : Nat → T) (h : i ≤ j) :
    seg A i (j+1) = seg A i j ++ [A j] := by simp [seg, h]

theorem seg_split (A : Nat → T) (a : i ≤ j) (b : j ≤ k) :
    seg A i k = seg A i j ++ seg A j k := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    simp [this,seg]
  | succ k ih =>
    by_cases h : j = k+1
    · subst j; simp
    have l : j ≤ k := by omega
    rw [seg_add A (Nat.le_trans a l), seg_add A l, ih l, List.append_assoc]

theorem seg_head (A : Nat → T) (h : i < j) :
    seg A i j = A i :: seg A (i+1) j := by
  rw [seg_split A (Nat.le_succ i) h,seg_add A (Nat.le_refl i)]
  simp

theorem seg_all {P : T → Prop} (h : ∀ n, P (A n)) (i j : Nat) : ∀ x ∈ seg A i j, P x := by
  induction j with
  | zero => simp [seg]
  | succ j ih =>
    by_cases e : i ≤ j
    · simp [seg,e]
      rintro x (hx|rfl)
      · exact ih x hx
      · exact h j
    · simp [seg,e]

structure Flow where
  A : Nat → T
  b : Nat → Nat
  tail : Nat → List T
  start : b 0 = 0
  grows : ∀ i, b i < b (i+1)
  inputs : ∀ i, Ready (A i)
  payload : ∀ i, ∀ x ∈ tail i, Ready x

namespace Flow

def block (f : Flow) (k : Nat) := seg f.A (f.b k) (f.b (k+1))
def node (f : Flow) (a : T) (k : Nat) := spine a (f.tail k)

def Good (f : Flow) (d : Option T) (a : T) (t : Nat) (x : T) : Prop :=
  ∃ k m, t ≤ m ∧ f.b k ≤ m ∧
    Red d (spine x (seg f.A t m)) (spine (f.node a k) (seg f.A (f.b k) m))

variable {d : Option T} {a x y : T} {f : Flow} {t : Nat}

theorem lower (f : Flow) (k : Nat) : k ≤ f.b k := by
  induction k with
  | zero => omega
  | succ k ih => exact Nat.lt_of_le_of_lt ih (f.grows k)

theorem seg_ready (f : Flow) (i j : Nat) : ∀ u ∈ seg f.A i j, Ready u := seg_all f.inputs _ _

theorem seg_ground (f : Flow) (i j : Nat) : ∀ u ∈ seg f.A i j, u.Ground :=
  fun u h => (f.seg_ready i j u h).1

theorem seg_pure (f : Flow) (i j : Nat) : ∀ u ∈ seg f.A i j, u.Pure :=
  fun u h => (f.seg_ground i j u h).2

theorem Good.start (f : Flow) (d : Option T) (a : T) (k : Nat) :
    f.Good d a (f.b k) (f.node a k) := ⟨k, f.b k, Nat.le_refl _, Nat.le_refl _, .refl⟩

theorem Good.back (h : f.Good d a t y) (e : Red d x y) : f.Good d a t x := by
  obtain ⟨k,m,l,r,u⟩ := h
  exact ⟨k,m,l,r,(e.spine _).trans u⟩

theorem Good.later (h : f.Good d a t x) (j : Nat) :
    ∃ k m, j ≤ m ∧ t ≤ m ∧ f.b k ≤ m ∧
    Red d (spine x (seg f.A t m)) (spine (f.node a k) (seg f.A (f.b k) m)) := by
  obtain ⟨k,m,l,r,u⟩ := h
  refine ⟨k,max j m,Nat.le_max_left _ _,by omega,by omega,?_⟩
  rw [seg_split f.A l (Nat.le_max_right j m), seg_split f.A r (Nat.le_max_right j m),
      spine_append, spine_append]
  exact u.spine _

theorem good_prefix (f : Flow) (d : Option T) (a x : T) (h : i ≤ j) :
    f.Good d a i x ↔ f.Good d a j (spine x (seg f.A i j)) := by
  constructor
  · intro g
    obtain ⟨k,m,l,_,r,u⟩ := g.later j
    rw [seg_split f.A h l, spine_append] at u
    exact ⟨k,m,l,r,u⟩
  · rintro ⟨k,m,l,r,u⟩
    refine ⟨k,m,Nat.le_trans h l,r,?_⟩
    rw [seg_split f.A h l, spine_append]
    exact u

theorem good_shift (f : Flow) (d : Option T) (a x : T) (i : Nat) :
    f.Good d a i x ↔ f.Good d a (i+1) (x ⬝ f.A i) := by
  simpa [seg_add f.A (Nat.le_refl i),spine] using f.good_prefix d a x (Nat.le_succ i)

end Flow

/-- Starting offsets of the successive lists in an infinite concatenation. -/
def boundary (w : Nat → List T) : Nat → Nat
  | 0 => 0
  | k+1 => boundary w k + (w k).length

variable {w : Nat → List T}

theorem boundary_lt (ne : ∀ k, w k ≠ []) (k : Nat) :
    boundary w k < boundary w (k+1) := by
  have := List.length_pos_iff.mpr (ne k)
  rw [boundary]
  omega

theorem boundary_mono (w : Nat → List T) (h : i ≤ j) :
    boundary w i ≤ boundary w j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    simp [this]
  | succ j ih =>
    by_cases e : i = j+1
    · subst i; exact Nat.le_refl _
    have := ih (by omega)
    rw [boundary]
    omega

theorem exists_place (ne : ∀ k, w k ≠ []) (n : Nat) :
    ∃ i, boundary w i ≤ n ∧ n < boundary w (i+1) := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl 0, boundary_lt ne 0⟩
  | succ n ih =>
    obtain ⟨i,l,r⟩ := ih
    by_cases e : n+1 < boundary w (i+1)
    · exact ⟨i,by omega,e⟩
    · exact ⟨i+1,by omega,by have := boundary_lt ne (i+1); omega⟩

theorem exists_stream (ne : ∀ k, w k ≠ []) (r : ∀ k, ∀ x ∈ w k, Ready x) :
    ∃ A : Nat → T, (∀ i, Ready (A i)) ∧
      ∀ k, seg A (boundary w k) (boundary w (k+1)) = w k := by
  let pos (n : Nat) := Classical.choose (exists_place ne n)
  have hp (n : Nat) : boundary w (pos n) ≤ n ∧ n < boundary w (pos n + 1) :=
    Classical.choose_spec (exists_place ne n)
  have hb (n : Nat) : n - boundary w (pos n) < (w (pos n)).length := by
    have h := hp n
    rw [boundary] at h
    omega
  let a (n : Nat) := (w (pos n))[n - boundary w (pos n)]'(hb n)
  refine ⟨a, fun n => r _ _ (List.getElem_mem _), ?_⟩
  intro k
  have he (j : Nat) (hj : j < (w k).length) : a (boundary w k+j) = (w k)[j] := by
    have h := hp (boundary w k+j)
    have hk : pos (boundary w k+j) = k := by
      rcases Nat.lt_trichotomy (pos (boundary w k+j)) k with lt | eq | gt
      · have := boundary_mono w (i := pos (boundary w k+j) + 1) lt
        omega
      · exact eq
      · have hm := boundary_mono w (i := k+1) gt
        rw [boundary] at hm
        omega
    simp [a,hk]
  have hs (j : Nat) (hj : j ≤ (w k).length) :
      seg a (boundary w k) (boundary w k+j) = (w k).take j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc,seg_add a (by omega),ih (by omega),he j hj,
          List.take_succ_eq_append_getElem (by omega)]
  rw [boundary,hs _ (Nat.le_refl _),List.take_length]

end HOmega
