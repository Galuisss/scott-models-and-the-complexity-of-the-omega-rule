import HOmega.Hit

namespace HOmega
variable {w b x y z p : T} {f : Flow} {l : List T} {t : Nat}

namespace Flow

def Respects (f : Flow) (w x y : T) : Prop :=
  ∀ {p : T}, p.Closed → ∀ t, f.Good none (w ⬝ w) t (p.fill x) ↔ f.Good none (w ⬝ w) t (p.fill y)

theorem Respects.symm (r : f.Respects w x y) : f.Respects w y x :=
  fun hp t => (r hp t).symm

theorem Respects.stack (r : f.Respects w x y) (hl : ∀ u ∈ l, u.Ground) (t : Nat) :
    f.Obs w x l t ↔ f.Obs w y l t := by
  have hc : (spine .atom l).Closed :=
    T.Closed.spine (x := .atom) trivial (fun u h => (hl u h).1)
  have v := r hc t
  have e (q : T) : (spine .atom l).fill q = spine q l :=
    spine_fill_pure _ _ (fun u h => (hl u h).2)
  rwa [e,e] at v

theorem Respects.ctx (r : f.Respects w x y) (h : z.Closed) : f.Respects w (z.fill x) (z.fill y) := by
  intro p hp t
  simp only [← T.fill_fill]
  exact r (hp.fill h) t

theorem omega_hole (e : ∀ u : T, u.Ground → f.Respects w (x ⬝ u) (y ⬝ u))
    (hl : ∀ u ∈ l, u.Ground) : f.Obs w x l t ↔ f.Obs w y l t := by
  cases l with
  | nil =>
    change f.Good none _ t x ↔ f.Good none _ t y
    rw [good_shift f _ _ x t,good_shift f _ _ y t]
    exact Respects.stack (e (f.A t) (f.inputs t).1) (l := []) (by simp) _
  | cons u l =>
    rw [List.forall_mem_cons] at hl
    exact Respects.stack (e u hl.1) hl.2 t

theorem transfer_iff (rig : Rigid) (n : NF w) (e : H x y)
    (hole : ∀ {L : List T} {u}, (∀ z ∈ L, z.Ground) → (f.Obs w x L u ↔ f.Obs w y L u)) :
    f.Respects w x y := by
  intro p hp t
  exact ⟨transfer_good rig n e (fun h => (hole h).mp) hp,
    transfer_good rig n e.symm (fun h => (hole h).mpr) hp⟩

theorem obs_sol (r : Route f none (w ⬝ w) b) (s : ∀ k, Sol (f.node (w ⬝ w) k))
    (hl : ∀ u ∈ l, u.Ground) (h : f.Obs w x l t) : Sol x := by
  obtain ⟨j,_,e⟩ := r.cofinal h
  exact ((s j).back e |>.head (f.seg_ground _ _)).head hl

/-- All contexts and all absolute offsets are quantified simultaneously. -/
theorem sound_ctx (rig : Rigid) (n : NF w) (r : Route f none (w ⬝ w) b)
    (s : ∀ k, Sol (f.node (w ⬝ w) k)) (e : H x y) : f.Respects w x y := by
  induction e with
  | red _ e =>
    intro p _ _
    exact ⟨fun h => r.preserve h (e.fill p),fun h => h.back (e.fill p)⟩
  | uns hp hq np nq =>
    apply transfer_iff rig n (.uns hp hq np nq)
    intro L t hl
    exact ⟨fun h => (np (obs_sol r s hl h)).elim, fun h => (nq (obs_sol r s hl h)).elim⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact fun hp t => (ih hp t).trans (ik hp t)
  | ctx _ hc ih => exact ih.ctx hc
  | omega hp hq e ih =>
    exact transfer_iff rig n (.omega hp hq e) (fun hl => omega_hole ih hl)

theorem sound (rig : Rigid) (n : NF w) (r : Route f none (w ⬝ w) b)
    (s : ∀ k, Sol (f.node (w ⬝ w) k)) (e : H x y) (t : Nat) :
    f.Good none (w ⬝ w) t x ↔ f.Good none (w ⬝ w) t y :=
  sound_ctx rig n r s e (p := .atom) trivial t

end Flow
end HOmega
