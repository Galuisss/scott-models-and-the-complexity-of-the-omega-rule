import HOmega.Separation
import HOmega.WellFounded

namespace HOmega
open Encoding
variable {a : Code} {s : Nat}

theorem Bar.no_path (p : Path a) (h : Bar a s) (e : s = p.s i) : False := by
  induction h generalizing i with
  | intro _ ih =>
    subst_vars
    exact ih (p.live i) (p.m i) (p.next i).symm

theorem path_of_not_bar (h : ¬ Bar a s) : ∃ p : Path a, p.s 0 = s := by
  classical
  have live {k : Nat} (e : ¬Bar a k) : a.mem k := by
    apply Classical.byContradiction
    exact fun n => e (.intro fun hk => (n hk).elim)
  have digit (k : {i // ¬ Bar a i}) : ∃ n, ¬Bar a (a.next k n) := by
    apply Classical.byContradiction
    exact fun bad => k.2 (.intro fun _ n => Classical.byContradiction fun hn => bad ⟨n,hn⟩)
  let d (k : {i // ¬Bar a i}) := Classical.choose (digit k)
  let step (k : {i // ¬Bar a i}) : {i // ¬Bar a i} :=
    ⟨a.next k (d k),Classical.choose_spec (digit k)⟩
  let u := Nat.rec (motive := fun _ => {i // ¬Bar a i}) ⟨s,h⟩ (fun _ x => step x)
  exact ⟨⟨fun k => (u k).val,fun k => d (u k),fun k => live (u k).property,fun _ => rfl⟩,rfl⟩

theorem bar_iff (a : Code) (s : Nat) : Bar a s ↔ ¬ ∃ p : Path a, p.s 0 = s := by
  constructor
  · rintro b ⟨p,e⟩
    exact b.no_path p e.symm
  · intro n
    exact Classical.byContradiction fun h => n (path_of_not_bar h)

/-- Tree well-foundedness reduces to closed sensible ω-equality. -/
theorem reduction (rig : Rigid) (a : Code) (s : Nat) :
    H (endpoint a false s) (endpoint a true s) ↔ Bar a s := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro h
    obtain ⟨p,rfl⟩ := path_of_not_bar h
    exact p.separate rig e
  · exact Bar.eq

end HOmega
