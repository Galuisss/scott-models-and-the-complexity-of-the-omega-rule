import HOmega.RepresentTree
import HOmega.MachineRigid

namespace HOmega
open Encoding

theorem barendregt_tree (a : Code) (s : Nat) :
    H (endpoint a false s) (endpoint a true s) ↔ Bar a s :=
  reduction rigid a s

theorem tree_hardness {P : ℕ → Prop} (h : Pi11 P) :
    ∃ a : Code, ∀ n, P n ↔ H (endpoint a false (Nat.pair n 0)) (endpoint a true (Nat.pair n 0)) := by
  obtain ⟨a,h⟩ := compile_pi11 h
  exact ⟨a,fun n => (h n).trans (barendregt_tree a _).symm⟩

end HOmega
