import Joint.Sem
import Joint.FlowForward
import Joint.FlowPsi

/-! The common Scott value for the whole family and for numeral applications. -/

namespace Joint

open HOmega HOmega.Encoding HOmega.T

universe u

variable {D : Type u} [CompletePartialOrder D] (M : Scott.Model D) (z : D) {p q : T}

theorem Family.scott (hp : Family p) (hq : Family q) : val M z p = val M z q := by
  have eq {t : T} (h : Family t) : val M z t = val M z (refAt 0 0) := by
    cases h with
    | base j n => exact scott_refAt M z j n
    | input a t j s n => exact scott_value M z a t j s n
  exact (eq hp).trans (eq hq).symm

private theorem output_mem (a : Code) (n : ℕ) : Family (output a n) := by
  cases n with
  | zero => exact .base 0 0
  | succ e => exact .input a e 0 (Nat.pair e 0) 0

theorem scott_output (a : Code) (n : ℕ) :
    val M z (output a n) = val M z (refAt 0 0) :=
  Family.scott M z (output_mem a n) (.base 0 0)

theorem scott_psi (a : Code) (n : ℕ) :
    val M z (psi a ⬝ num n) = val M z (refAt 0 0) :=
  (sound M z (psi_beta a n)).trans (scott_output M z a n)

variable {X : Type u} [PartialOrder X] (N : Scott.Full X) (d : Scott.Full.HasDirectedJoins X)
  (ρ : ℕ → X)
include d

/-- Transfer closed equations to the representability formulation of a model. -/
private theorem full_of_scott (hp : p.Ground) (hq : q.Ground)
    (eq : ∀ {Y : Type u} [CompletePartialOrder Y] (L : Scott.Model Y) (y : Y),
      val L y p = val L y q) : N.val (toScott p) ρ = N.val (toScott q) ρ := by
  let _ : CompletePartialOrder X := N.pointed d
  rw [N.agrees, N.agrees, N.model.eval_closed (toScott_closed hp),
    N.model.eval_closed (toScott_closed hq)]
  exact eq N.model ⊥

theorem Family.full (hp : Family p) (hq : Family q) :
    N.val (toScott p) ρ = N.val (toScott q) ρ :=
  full_of_scott N d ρ hp.ground hq.ground (fun L y => Family.scott L y hp hq)

theorem full_output (a : Code) (n : ℕ) :
    N.val (toScott (output a n)) ρ = N.val (toScott (refAt 0 0)) ρ :=
  Family.full N d ρ (output_mem a n) (.base 0 0)

theorem full_psi (a : Code) (n : ℕ) :
    N.val (toScott (psi a ⬝ num n)) ρ = N.val (toScott (refAt 0 0)) ρ :=
  full_of_scott N d ρ ((psi_ready a).1.app (num_ground n)) (refAt_ground 0 0)
    (fun L y => scott_psi L y a n)

end Joint
