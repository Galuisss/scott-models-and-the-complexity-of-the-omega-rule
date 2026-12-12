module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.ScottContinuity.Prod
public import Mathlib.Order.CompactlyGenerated.Basic

@[expose] public section

/-! Scott-continuous reflexive objects and their common idempotent lower bounds. -/

namespace Scott

universe u v

abbrev SC (X : Type u) (Y : Type v) [PartialOrder X] [PartialOrder Y] :=
  { f : X → Y // ScottContinuous f }

structure Model (D : Type u) [PartialOrder D] where
  F : D → SC D D
  G : SC D D → D
  contF : ScottContinuous F
  contG : ScottContinuous G
  FG : ∀ f, F (G f) = f

variable {D : Type u} [PartialOrder D] (M : Model D)

def Model.app (x y : D) : D := (M.F x).val y

@[simp] theorem Model.beta (f : SC D D) (x : D) : M.app (M.G f) x = f.val x := by
  simp [Model.app, M.FG]

theorem Model.app_mono {x x' y y' : D} (hx : x ≤ x') (hy : y ≤ y') :
    M.app x y ≤ M.app x' y' :=
  le_trans ((M.F x).property.monotone hy)
    (show (M.F x).val y' ≤ (M.F x').val y' from
      (show (M.F x).val ≤ (M.F x').val from M.contF.monotone hx) y')

/-- Axioms for the intermediate order argument, discharged from the term interpretation. -/
structure Core where
  A : Set D
  ne : A.Nonempty
  dirClosed : ∀ {s : Set D} {x : D}, s.Nonempty → DirectedOn (· ≤ ·) s →
    IsLUB s x → s ⊆ A → x ∈ A
  row : ∀ {a : D}, a ∈ A → ∀ x, IsGreatest {b | b ∈ A ∧ b ≤ a ∧ b ≤ x} (M.app a x)
  eta : ∀ {a : D}, a ∈ A → a ≤ M.G (M.F a)
  bounded : ∃ b : D, ∀ a ∈ A, a ≤ b
  meetAll : ∀ {z : D}, (∀ b : D, (∀ a ∈ A, a ≤ b) → z ≤ b) →
    ∃ c ∈ A, ∀ a ∈ A, a ≤ z → a ≤ c

end Scott
