import HOmega.MachineRigid
import HOmega.ModelSol

namespace HOmega.OpenH
open T Probe

variable {p q r : T} {n : Nat}

private theorem rigid_at (h : OpenH p q) (hp : p.Scoped n) (hq : q.Scoped n)
    (e : Red none q r) (nf : NF r) : Red none p r := by
  induction n generalizing p q r with
  | zero =>
    have g := (OpenH.closed_iff ⟨hp,h.sound.1⟩ ⟨hq,h.sound.2.1⟩).mp h
    exact g.headNF.2 (l := []) (by simp) nf e
  | succ n ih =>
    have pp := h.sound.1
    have pr := e.pure h.sound.2.1
    apply red_uninst_atom pp pr
    apply Agree.of_normal _ (nf_inst_atom nf pr)
    apply Monitor.reflect _ (bnf_inst_atom nf.bnf)
    refine ⟨size (r.inst .atom),fun m hm => ?_⟩
    have g := tuple_ground m
    have z := finite_sample (bnf_inst_atom nf.bnf) hm
    rw [fill_inst_atom pr g.closed] at z
    obtain ⟨y,hy,ex⟩ := z
    rw [fill_inst_atom pr g.closed,fill_inst_atom pp g.closed]
    have k : OpenH (p.inst (tuple m)) (q.inst (tuple m)) := by
      apply h.sub (σ := ext (tuple m) var)
      rintro (_|i)
      · exact g.pure
      · trivial
    exact ⟨y,hy,ih k (hp.inst (g.closed.scoped n)) (hq.inst (g.closed.scoped n))
      ((red_sub e (ext (tuple m) var)).trans ex) hy,ex⟩

/-- Every open Hω-equation preserves each finite βη-normal result. -/
theorem preserve_normal (h : OpenH p q) (e : Red none q r) (nf : NF r) : Red none p r := by
  obtain ⟨i,hp⟩ := p.scope_bound
  obtain ⟨j,hq⟩ := q.scope_bound
  exact rigid_at h (hp.mono (Nat.le_max_left i j)) (hq.mono (Nat.le_max_right i j)) e nf

theorem rigid (h : OpenH p q) (nf : NF q) : Red none p q :=
  h.preserve_normal .refl nf

end HOmega.OpenH
