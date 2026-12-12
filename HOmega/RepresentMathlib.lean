import HOmega.Represent
import HOmega.Hierarchy

namespace HOmega.Represent

variable {n : ℕ}

private theorem iterate_vector (f : List.Vector ℕ n → ℕ)
    (g : List.Vector ℕ (n+2) → ℕ) (v : Args n) (j : ℕ) :
    iterate (fun z => f (List.Vector.ofFn z)) (fun z => g (List.Vector.ofFn z)) v j =
      Nat.rec (motive := fun _ => ℕ) (f (List.Vector.ofFn v))
        (fun k r => g (List.Vector.cons k (List.Vector.cons r (List.Vector.ofFn v)))) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate, ih]
    rfl

/-- Transport Mathlib's multi-argument primitive recursion syntax to SKI instructions. -/
theorem of_vector {f : List.Vector ℕ n → ℕ} (h : Nat.Primrec' f) :
    Nonempty (PR n (fun x => f (List.Vector.ofFn x))) := by
  induction h with
  | zero => exact ⟨.zero 0⟩
  | succ => exact ⟨.succ⟩
  | get i =>
    simp only [List.Vector.get_ofFn]
    exact ⟨.proj i⟩
  | @comp m n f g _ _ hf hg =>
    obtain ⟨p⟩ := hf
    exact ⟨.comp (g := fun i x => g i (List.Vector.ofFn x)) p (fun i => Classical.choice (hg i))⟩
  | @prec n f g _ _ hf hg =>
    obtain ⟨p⟩ := hf
    obtain ⟨q⟩ := hg
    have r := PR.prec p q
    have e : primrec (fun z => f (List.Vector.ofFn z)) (fun z => g (List.Vector.ofFn z)) =
        fun v : Args (n+1) => Nat.rec (motive := fun _ => ℕ) (f (List.Vector.ofFn v).tail)
          (fun k r => g (List.Vector.cons k (List.Vector.cons r (List.Vector.ofFn v).tail)))
          (List.Vector.ofFn v).head := by
      funext v
      rw [primrec, iterate_vector, List.Vector.head_ofFn, List.Vector.tail_ofFn]
      rfl
    rw [e] at r
    exact ⟨r⟩

theorem of_primrec₂ {f : ℕ → ℕ → ℕ} (h : Primrec₂ f) : Nonempty (PR 2 (binary f)) :=
  of_vector (Nat.Primrec'.prim_iff₂.mpr h)

end HOmega.Represent
