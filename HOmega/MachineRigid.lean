import HOmega.MachineProbeReflect
import HOmega.AtomAbstract
import HOmega.Eval

namespace HOmega
open T Probe

variable {p q r x y b u v : T} {i j k n : Nat} {l s : List T}

namespace Probe

theorem spine_pure (hp : p.Pure) (hl : ∀ t ∈ l, t.Pure) : (spine p l).Pure := by
  induction l generalizing p with
  | nil => exact hp
  | cons q l ih =>
    rw [List.forall_mem_cons] at hl
    exact ih (p := p ⬝ q) ⟨hp,hl.1⟩ hl.2

theorem scoped_some (p : T) : ∃ n, p.Scoped n := by
  induction p with
  | atom => exact ⟨0,trivial⟩
  | var i => exact ⟨i+1,Nat.lt_succ_self _⟩
  | lam b ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n,h.mono (Nat.le_succ _)⟩
  | app p q ih ik =>
    obtain ⟨i,a⟩ := ih
    obtain ⟨j,b⟩ := ik
    exact ⟨max i j,a.mono (Nat.le_max_left ..),b.mono (Nat.le_max_right ..)⟩

theorem scoped_stack (l : List T) : ∃ n, ∀ t ∈ l, t.Scoped n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons p l ih =>
    obtain ⟨i,a⟩ := scoped_some p
    obtain ⟨j,b⟩ := ih
    exact ⟨max i j,List.forall_mem_cons.mpr
      ⟨a.mono (Nat.le_max_left ..),fun t h => (b t h).mono (Nat.le_max_right ..)⟩⟩

def ClosedTest (p q : T) : Prop :=
  ∀ {l : List T} {x : T}, l ≠ [] → (∀ t ∈ l, t.Ground) → NF x →
    Red none (spine p l) x → Red none (spine q l) x

theorem spine_inst (hp : p.Closed) (l : List T) (x : T) :
    (spine p l).inst x = spine p (l.map (·.inst x)) := by
  rw [inst,spine_sub,hp.sub]
  rfl

/-- One free variable at a time is instantiated with all sufficiently large tuples.
    Its role as a fresh constant is then recovered by probe reflection. -/
theorem ClosedTest.open_args (h : ClosedTest p q) (hp : p.Ground) (hq : q.Ground)
    (a : l ≠ []) (hl : ∀ t ∈ l, t.Pure) (hs : ∀ t ∈ l, t.Scoped n)
    (hx : NF x) (e : Red none (spine p l) x) : Red none (spine q l) x := by
  induction n generalizing l x with
  | zero => exact h a (fun t ht => ⟨hs t ht,hl t ht⟩) hx e
  | succ n ih =>
    have px := e.pure (spine_pure hp.pure hl)
    have pq := spine_pure hq.pure hl
    apply red_uninst_atom pq px
    apply Agree.of_normal _ (nf_inst_atom hx px)
    apply Monitor.reflect _ (bnf_inst_atom hx.bnf)
    refine ⟨size (x.inst .atom),fun m hm => ?_⟩
    have g := tuple_ground m
    have z := finite_sample (bnf_inst_atom hx.bnf) hm
    rw [fill_inst_atom px g.closed] at z
    obtain ⟨y,hy,ex⟩ := z
    rw [fill_inst_atom px g.closed,fill_inst_atom pq g.closed,spine_inst hq.closed]
    refine ⟨y,hy,?_,ex⟩
    apply ih
    · simpa
    · intro t ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      exact (hl _ hu).inst g.pure
    · intro t ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      exact (hs _ hu).inst (g.closed.scoped n)
    · exact hy
    · rw [← spine_inst hp.closed]
      exact (red_sub e (ext (tuple m) var)).trans ex

theorem ClosedTest.full (h : ClosedTest p q) (hp : p.Ground) (hq : q.Ground) : SameHeadNF p q := by
  intro l x hl hx e
  by_cases empty : l = []
  · subst l
    change Red none p x at e
    have r := red_fresh e
    obtain ⟨y,hy,ey⟩ := fresh_normal hx.bnf
    have s : Red none (fresh q) y := by
      rw [fresh,hq.closed.ren]
      rw [fresh,hp.closed.ren] at r
      exact h.open_args hp hq (l := [.var 0]) (n := 1) (by simp) (by simp [T.Pure])
        (by simp [T.Scoped]) hy (r.trans ey)
    have k : Agree (fresh q) (fresh x) := ⟨y,hy,s,ey⟩
    exact (k.lam.move (.single .eta) (.single .eta)).of_normal hx
  · obtain ⟨n,u⟩ := scoped_stack l
    exact h.open_args hp hq empty hl u hx e

theorem ClosedTest.omega (h : ∀ t : T, t.Ground → SameHeadNF (p ⬝ t) (q ⬝ t)) :
    ClosedTest p q := by
  rintro (_|⟨a,l⟩) x hn hl hx e
  · contradiction
  · rw [List.forall_mem_cons] at hl
    exact h a hl.1 (l := l) (fun t ht => (hl.2 t ht).pure) hx e

theorem ClosedTest.uns (hp : p.Ground) (h : ¬Sol p) : ClosedTest p q := by
  intro l x _ hl hx e
  exact False.elim (h ⟨l,x,hl,⟨e.ground (hp.spine hl),hx⟩,e⟩)

theorem test_ctx (h : SameHeadNF p q) (hp : p.Ground) (hq : q.Ground) (c : T) :
    SameHeadNF (c.fill p) (c.fill q) := by
  intro l n hl nh e
  have f (a : T) : (spine c l).fill a = spine (c.fill a) l := by
    rw [spine_fill,List.map_congr_left (g := id) (fun t ht => (hl t ht).fill a),List.map_id]
  rw [← f] at e ⊢
  exact h.ctx hp hq _ nh e

end Probe

theorem H.headNF (h : H p q) : SameHeadNF p q ∧ SameHeadNF q p := by
  induction h with
  | red _ e =>
    exact ⟨fun _ hn r => (e.spine _).to_normal r hn, fun _ _ r => (e.spine _).trans r⟩
  | uns hp hq ap aq =>
    exact ⟨ClosedTest.full (ClosedTest.uns hp ap) hp hq,ClosedTest.full (ClosedTest.uns hq aq) hq hp⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik =>
    exact ⟨fun l n r => ik.1 l n (ih.1 l n r),fun l n r => ih.2 l n (ik.2 l n r)⟩
  | ctx e _ ih =>
    exact ⟨test_ctx ih.1 e.ground.1 e.ground.2 _,test_ctx ih.2 e.ground.2 e.ground.1 _⟩
  | omega hp hq _ ih =>
    exact ⟨ClosedTest.full (ClosedTest.omega (fun t g => (ih t g).1)) hp hq,
      ClosedTest.full (ClosedTest.omega (fun t g => (ih t g).2)) hq hp⟩

/-- Finite βη-normal forms are rigid for the sensible ω-rule. -/
theorem rigid : Rigid := by
  intro p q h n
  exact h.headNF.2 (l := []) (by simp) n .refl

end HOmega
