import HOmega.Syntax

namespace HOmega
variable {d : Option T} {x y z u v : T} {n : Nat}

namespace Red

theorem left (h : Red d x y) (q : T) : Red d (x ⬝ q) (y ⬝ q) :=
  h.map (· ⬝ q) One.left

theorem right (h : Red d x y) (p : T) : Red d (p ⬝ x) (p ⬝ y) :=
  h.map (p ⬝ ·) One.right

theorem lam (h : Red d x y) : Red d (.lam x) (.lam y) :=
  h.map T.lam One.lam

theorem app (h : Red d x y) (k : Red d u v) : Red d (x ⬝ u) (y ⬝ v) :=
  (h.left u).trans (k.right y)

theorem spine (h : Red d x y) (l : List T) : Red d (spine x l) (spine y l) := by
  induction l generalizing x y with
  | nil => exact h
  | cons a l ih => exact ih (h.left a)

theorem beta {b a : T} : Red d (.lam b ⬝ a) (b.inst a) := .single .beta

theorem fill (h : Red d x y) (c : T) : Red d (c.fill x) (c.fill y) := by
  induction c with
  | atom => exact h
  | var => exact .refl
  | lam b ih => exact ih.lam
  | app p q hp hq => exact hp.app hq
end Red

namespace T

@[simp] theorem fill_atom (x : T) : atom.fill x = x := rfl
@[simp] theorem fill_var (i : Nat) (x : T) : (var i).fill x = var i := rfl
@[simp] theorem fill_lam (b x : T) : (lam b).fill x = lam (b.fill x) := rfl
@[simp] theorem fill_app (p q x : T) : (p ⬝ q).fill x = p.fill x ⬝ q.fill x := rfl
@[simp] theorem ren_atom (f : Nat → Nat) : atom.ren f = atom := rfl
@[simp] theorem sub_atom (s : Nat → T) : atom.sub s = atom := rfl

theorem fill_fill (x y z : T) : (x.fill y).fill z = x.fill (y.fill z) := by
  induction x <;> simp [*]

theorem Pure.fill (hx : x.Pure) (y : T) : x.fill y = x := by
  induction x with
  | atom => contradiction
  | var => rfl
  | lam b ih => rw [fill_lam, ih hx]
  | app p q hp hq => rw [fill_app, hp hx.1, hq hx.2]

theorem fill_pure (x : T) (h : y.Pure) : (x.fill y).Pure := by
  induction x with
  | atom => exact h
  | var => trivial
  | lam _ ih => exact ih
  | app _ _ hp hq => exact ⟨hp,hq⟩

theorem Scoped.fill (h : x.Scoped n) (hy : y.Closed) : (x.fill y).Scoped n := by
  induction x generalizing n with
  | atom => exact hy.scoped n
  | var => exact h
  | lam _ ih => exact ih h
  | app _ _ hp hq => exact ⟨hp h.1,hq h.2⟩

theorem Closed.fill (h : x.Closed) (hy : y.Closed) : (x.fill y).Closed :=
  Scoped.fill h hy

theorem Closed.fill_ground (h : x.Closed) (hy : y.Ground) : (x.fill y).Ground :=
  ⟨h.fill hy.1, T.fill_pure x hy.2⟩

theorem Ground.closed (h : x.Ground) : x.Closed := h.1
theorem Ground.pure (h : x.Ground) : x.Pure := h.2
theorem Ground.app (h : x.Ground) (k : y.Ground) : (x ⬝ y).Ground :=
  ⟨h.1.app k.1,h.2,k.2⟩
theorem Ground.left (h : (x ⬝ y).Ground) : x.Ground := ⟨h.1.1,h.2.1⟩
theorem Ground.right (h : (x ⬝ y).Ground) : y.Ground := ⟨h.1.2,h.2.2⟩

theorem fill_ren (x : T) (f : Nat → Nat) (h : y.Closed) :
    (x.ren f).fill y = (x.fill y).ren f := by
  induction x generalizing f with
  | atom => exact (h.ren f).symm
  | var => rfl
  | lam _ ih => simp [ih]
  | app _ _ hp hq => simp [hp, hq]

theorem fill_sub (x : T) (s : Nat → T) (h : y.Closed) :
    (x.sub s).fill y = (x.fill y).sub (fun i => (s i).fill y) := by
  induction x generalizing s with
  | atom => exact (h.sub _).symm
  | var => rfl
  | lam _ ih =>
    rw [sub_lam, fill_lam, ih, fill_lam, sub_lam]
    have he : (fun i => (up s i).fill y) = up (fun i => (s i).fill y) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact fill_ren _ _ h
    rw [he]
  | app _ _ hp hq => simp [hp, hq]

theorem fill_inst (b u : T) (h : y.Closed) :
    (b.inst u).fill y = (b.fill y).inst (u.fill y) := by
  unfold inst
  rw [fill_sub _ _ h]
  congr 1
  funext i
  cases i <;> rfl

theorem Pure.ren (h : x.Pure) (f : Nat → Nat) : (x.ren f).Pure := by
  induction x generalizing f with
  | atom => contradiction
  | var => trivial
  | lam _ ih => exact ih h _
  | app _ _ hp hq => exact ⟨hp h.1 f, hq h.2 f⟩

theorem Pure.sub (h : x.Pure) {s : Nat → T} (g : ∀ i, (s i).Pure) : (x.sub s).Pure := by
  induction x generalizing s with
  | atom => contradiction
  | var i => exact g i
  | lam _ ih =>
    apply ih h (s := up s)
    rintro (_|i)
    · trivial
    · exact (g i).ren _
  | app _ _ hp hq => exact ⟨hp h.1 g,hq h.2 g⟩

theorem Pure.inst (h : x.Pure) (k : y.Pure) : (x.inst y).Pure := by
  apply h.sub (s := ext y var)
  rintro (_|i)
  · exact k
  · trivial

theorem pure_ren (x : T) (f : Nat → Nat) : (x.ren f).Pure ↔ x.Pure := by
  induction x generalizing f <;> simp [Pure, *]

theorem scoped_ren (x : T) (f : Nat → Nat) (m n : Nat)
    (hf : ∀ i, f i < m → i < n) (h : (x.ren f).Scoped m) : x.Scoped n := by
  induction x generalizing f m n with
  | atom => trivial
  | var i => exact hf i h
  | lam _ ih =>
    apply ih (upRen f) (m+1) (n+1) _ h
    rintro (_|i) hi
    · omega
    · exact Nat.succ_lt_succ (hf i (Nat.lt_of_succ_lt_succ hi))
  | app _ _ hp hq => exact ⟨hp _ _ _ hf h.1, hq _ _ _ hf h.2⟩

theorem Closed.spine (hx : x.Closed) {l : List T} (hl : ∀ u ∈ l, u.Closed) :
    (spine x l).Closed := by
  induction l generalizing x with
  | nil => exact hx
  | cons _ _ ih =>
    rw [List.forall_mem_cons] at hl
    exact ih (hx.app hl.1) hl.2

theorem Ground.spine (hx : x.Ground) {l : List T} (hl : ∀ u ∈ l, u.Ground) :
    (spine x l).Ground := by
  induction l generalizing x with
  | nil => exact hx
  | cons _ _ ih =>
    rw [List.forall_mem_cons] at hl
    exact ih (hx.app hl.1) hl.2

end T

theorem spine_fill (x : T) (l : List T) (a : T) :
    (spine x l).fill a = spine (x.fill a) (l.map (·.fill a)) := by
  induction l generalizing x with
  | nil => rfl
  | cons q l ih => exact ih (x ⬝ q)

theorem One.pure (h : One d x y) (hx : x.Pure) : y.Pure := by
  induction h with
  | delta => contradiction
  | beta => exact T.Pure.inst hx.1 hx.2
  | eta => exact (T.pure_ren ..).mp hx.1
  | lam _ ih => exact ih hx
  | left _ ih => exact ⟨ih hx.1,hx.2⟩
  | right _ ih => exact ⟨hx.1,ih hx.2⟩

theorem One.scoped (h : One d x y) (hd : Valid d) (hx : x.Scoped n) : y.Scoped n := by
  induction h generalizing n with
  | delta e => exact (hd _ e).scoped n
  | beta => exact T.Scoped.inst hx.1 hx.2
  | eta => exact T.scoped_ren _ Nat.succ (n+1) n (fun _ h => Nat.lt_of_succ_lt_succ h) hx.1
  | lam _ ih => exact ih hx
  | left _ ih => exact ⟨ih hx.1,hx.2⟩
  | right _ ih => exact ⟨hx.1,ih hx.2⟩

theorem valid_none : Valid none := by intro _ h; cases h
theorem One.ground (h : One none x y) (hx : x.Ground) : y.Ground :=
  ⟨h.scoped valid_none hx.1,h.pure hx.2⟩

theorem Red.pure (h : Red d x y) (hx : x.Pure) : y.Pure := by
  induction h with
  | refl => exact hx
  | step e _ ih => exact ih (e.pure hx)

theorem Red.ground (h : Red none x y) (hx : x.Ground) : y.Ground := by
  induction h with
  | refl => exact hx
  | step e _ ih => exact ih (e.ground hx)

end HOmega
