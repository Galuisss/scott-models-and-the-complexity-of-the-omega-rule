import Joint.Flow
import Joint.Heta
import Joint.KernelPsi
import Joint.Reflection
import Joint.SemFamily
import Joint.ScottExtras

/-!
# Scott models and the complexity of the omega rule

All fields of `Slice` refer to the same closed abstraction.
The universe of the models is arbitrary. The witness `psi a` depends only
on the tree program, and not on the choice of universe or model.
-/

namespace Joint

open HOmega HOmega.Encoding

universe u

/-- Syntax and semantics of the numeral instances of one function. -/
structure Slice (f : T) : Prop where
  normal : Ready f
  abstraction : ∃ b, f = .lam b
  ground : ∀ n, (f ⬝ num n).Ground
  solvable : ∀ n, Sol (f ⬝ num n)
  redex : ∀ n, OnlyRedex (f ⬝ num n) []
  beta : ∀ i j, Scott.BEqv (toScott (f ⬝ num i)) (toScott (f ⬝ num j)) ↔ i = j
  betaEta : ∀ i j, Scott.BEtaEqv (toScott (f ⬝ num i)) (toScott (f ⬝ num j)) ↔ i = j
  heta : ∀ i j, Heta (f ⬝ num i) (f ⬝ num j) ↔ i = j
  tree : ∀ i j, Bohm.EqBT (f ⬝ num i) (f ⬝ num j)
  observation : ∀ i j (c r : T), BNF r →
    (BetaRed (c.fill (f ⬝ num i)) r ↔ BetaRed (c.fill (f ⬝ num j)) r)
  scott : ∀ {D : Type u} [CompletePartialOrder D] (M : Scott.Model D) (ρ : ℕ → D) (i j : ℕ),
    M.eval (toScott (f ⬝ num i)) ρ = M.eval (toScott (f ⬝ num j)) ρ
  full : ∀ {D : Type u} [PartialOrder D] (N : Scott.Full D), Scott.Full.HasDirectedJoins D →
    ∀ (ρ : ℕ → D) (i j : ℕ), N.val (toScott (f ⬝ num i)) ρ = N.val (toScott (f ⬝ num j)) ρ

theorem slice (a : Code) (live : ∀ e, a.mem (Nat.pair e 0)) : Slice.{u} (psi a) := by
  have eq (i j : ℕ) :
      Scott.BEtaEqv (toScott (psi a ⬝ num i)) (toScott (psi a ⬝ num j)) ↔ i = j := by
    refine ⟨fun h => (psi_heta a live i j).mp
      (reflect_betaEta (psi_ground a i).pure (psi_ground a j).pure h), ?_⟩
    rintro rfl
    exact .refl
  refine ⟨psi_ready a, psi_lam a, psi_ground a, psi_sol a, psi_redex a, ?_, eq,
    psi_heta a live, psi_bohm_pair a, psi_context_pair a, ?_, ?_⟩
  · intro i j
    refine ⟨fun h => (eq i j).mp h.betaEta, ?_⟩
    rintro rfl
    exact .refl _
  · intro D _ M ρ i j
    rw [M.eval_closed (toScott_closed (psi_ground a i)),
        M.eval_closed (toScott_closed (psi_ground a j))]
    exact (scott_psi M ⊥ a i).trans (scott_psi M ⊥ a j).symm
  · intro D _ N d ρ i j
    exact (full_psi N d ρ a i).trans (full_psi N d ρ a j).symm

/-- Numeric index 0 and the successors of members of P make up one
equivalence class. Every other index is a singleton. -/
theorem prescribed {P : ℕ → Prop} (hp : SetPi11 P) :
    ∃ f : T, Slice.{u} f ∧ ∀ i j,
      H (f ⬝ num i) (f ⬝ num j) ↔ i = j ∨ accepted P i ∧ accepted P j := by
  obtain ⟨a,live,_,h⟩ := classification ((setPi11_iff P).mp hp)
  exact ⟨psi a, slice a live, h⟩

/-- One reference argument suffices for completeness, even by primitive
recursive injections. -/
theorem single_function :
    ∃ f : T, Slice.{u} f ∧
      CompleteSet (fun n => H (f ⬝ num n) (f ⬝ num 0)) ∧
      Universal.Strong (fun n => H (f ⬝ num n) (f ⬝ num 0)) := by
  obtain ⟨a,live,h⟩ := psi_strong
  exact ⟨psi a, slice a live, complete_of_strong h, h⟩

end Joint
