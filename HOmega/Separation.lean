import HOmega.Sound
import HOmega.Marker
import HOmega.Encoding

namespace HOmega

variable {f : Flow} {w v b : T}

/-- Removing the second self-application would erase the distinguished constant
    from a configuration from which it must still be reachable. -/
theorem disjoint {g : Flow} (r : Route f (some b) .atom b) (eqA : g.A = f.A)
    (hw : Ready w) (hl : ∃ u, w = .lam u)
    (hr : One none (w ⬝ w) (b.fill (w ⬝ w)))
    (hv : NF v) (ne : w ≠ v) :
    ¬ g.Good none (v ⬝ v) 0 (f.node (w ⬝ w) 0) := by
  rintro ⟨k,m,_,_,h⟩
  rw [eqA] at h
  have eq : (spine (f.node .atom 0) (seg f.A 0 m)).fill (w ⬝ w) =
      spine (f.node (w ⬝ w) 0) (seg f.A 0 m) := by
    unfold Flow.node
    rw [spine_fill_pure _ _ (f.seg_pure _ _),
        spine_fill_pure _ _ (fun u h => (f.payload 0 u h).1.2)]
    rfl
  rw [← eq] at h
  obtain ⟨z,p,e⟩ := h.mark hw.1 hw.2 hl hr
  have g0 := Flow.Good.start f (some b) .atom 0
  rw [f.start] at g0
  have g' := (f.good_prefix _ _ _ (Nat.zero_le m)).mp g0
  apply (r.preserve g' p).has_atom
  rw [Flow.node, ← spine_append] at e
  apply unmark_target hw.1 hw.2 hl hv ne _ e
  intro u hu
  rcases List.mem_append.mp hu with j|j
  · exact (g.payload _ _ j).2
  · exact (f.seg_ready _ _ _ j).2

namespace Encoding

def endpoint (a : Code) (i : Bool) (s : Nat) := W a i ⬝ W a i ⬝ num s ⬝ num 0

theorem endpoint_ground (a : Code) (i : Bool) (s : Nat) : (endpoint a i s).Ground :=
  (((W_ground a i).app (W_ground a i)).app (num_ground s)).app (num_ground 0)

theorem endpoint_sol {a : Code} {s : Nat} (i : Bool) (h : a.mem s) : Sol (endpoint a i s) := by
  refine ⟨[K ⬝ I,K'], I,?_,⟨I_ground,I_nf⟩,solvable i h⟩
  simp only [List.forall_mem_cons]
  exact ⟨K_ground.app I_ground,K'_ground,by simp⟩

structure Path (a : Code) where
  s : Nat → Nat
  m : Nat → Nat
  live : ∀ k, a.mem (s k)
  next : ∀ k, s (k+1) = a.next (s k) (m k)

namespace Path
variable {a : Code}

theorem stream (p : Path a) :
    ∃ f : Flow, (∀ k, f.tail k = [num (p.s k), num 0]) ∧
      ∀ k, f.block k = block (p.m k) := by
  let w (k : Nat) := block (p.m k)
  have n : ∀ k, w k ≠ [] := fun k => block_nonempty _
  obtain ⟨A,r,h⟩ := exists_stream n fun k x hx => ⟨block_ground _ _ hx,block_nf _ _ hx⟩
  let f : Flow :=
    { A := A, b := boundary w, tail := fun k => [num (p.s k),num 0]
      start := rfl
      grows := boundary_lt n
      inputs := r
      payload := by
        intro k u e
        simp at e
        rcases e with rfl|rfl <;> exact ⟨num_ground _,num_nf _⟩ }
  exact ⟨f,fun _ => rfl,h⟩

theorem separate (p : Path a) (rig : Rigid) :
    ¬ H (endpoint a false (p.s 0)) (endpoint a true (p.s 0)) := by
  obtain ⟨f,s,b⟩ := p.stream
  have he (i : Bool) (k : Nat) : f.node (W a i ⬝ W a i) k = endpoint a i (p.s k) := by
    rw [Flow.node,s]; rfl
  have sol (k : Nat) : Sol (f.node (W a false ⬝ W a false) k) :=
    (he _ _).symm ▸ endpoint_sol false (p.live k)
  have l : Route f none (W a false ⬝ W a false)
      ((B a false).fill (W a false ⬝ W a false)) := by
    refine ⟨valid_none,Focus.self (W_nf _ _) (root _ _),?_⟩
    intro k
    rw [Flow.node,Flow.node,s,s,b,p.next]
    exact project _ ((W_closed _ _).app (W_closed _ _)) (p.live k) (.single (root _ _))
  have r : Route f (some (B a true)) .atom (B a true) := by
    have eq : (B a true).fill .atom = B a true := by
      generalize B a true = z
      induction z <;> simp [*]
    refine ⟨?_,Focus.atom _,?_⟩
    · intro y e; rw [← Option.some.inj e]; exact B_closed _ _
    · intro k
      rw [Flow.node,Flow.node,s,s,b,p.next]
      have g : Red (some (B a true)) .atom ((B a true).fill .atom) := by
        rw [eq]; exact .single (.delta rfl)
      have z := project (p.m k) (x := .atom) trivial (p.live k) g
      rw [eq] at z
      exact z
  intro h
  rw [← he,← he] at h
  have z := Flow.Good.start f none (W a false ⬝ W a false) 0
  rw [f.start] at z
  exact disjoint r rfl ⟨W_ground _ _,W_nf _ _⟩ ⟨_,rfl⟩ (root _ _) (W_nf _ _) (Ne.symm (W_ne a))
    ((Flow.sound rig (W_nf _ _) l sol h 0).mp z)

end Path
end Encoding
end HOmega
