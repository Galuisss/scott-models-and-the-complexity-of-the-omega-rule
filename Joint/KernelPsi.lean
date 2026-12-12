import Joint.KernelRedex
import Joint.FlowPsi

/-! # Redex positions before and after selecting a program -/

namespace Joint

open HOmega HOmega.Encoding

theorem psi_redex (a : Code) (n : Nat) : OnlyRedex (psi a ⬝ num n) [] :=
  OnlyRedex.root (psi_ready a).2 (num_nf n)

theorem output_redex (a : Code) (n : Nat) :
    OnlyRedex (output a n) [false, false, false, false] := by
  cases n with
  | zero => exact refAt_redex 0 0
  | succ e => exact value_redex a e 0 (Nat.pair e 0) 0

end Joint
