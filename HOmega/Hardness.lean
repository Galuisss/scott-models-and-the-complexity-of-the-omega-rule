import HOmega.GodelBasic
import HOmega.TreeTheorem

namespace HOmega
open Encoding Encodable Denumerable

/-- The word problem on Gödel numbers of pairs of terms. The rules of H
    imply that both terms of every accepted pair are closed and pure. -/
def Word (n : ℕ) : Prop :=
  H (ofNat (T × T) n).1 (ofNat (T × T) n).2

theorem word_code (p q : T) : Word (encode (p,q)) ↔ H p q := by
  rw [Word, ofNat_encode]

theorem num_inj : Function.Injective num := by
  intro m n e
  induction m generalizing n with
  | zero => cases n <;> simp_all only [num,K,T.lam.injEq,reduceCtorEq]
  | succ m ih =>
    cases n with
    | zero => simp [num,K] at e
    | succ n =>
      obtain ⟨_,h⟩ := T.app.inj (T.lam.inj (T.lam.inj e))
      exact congrArg Nat.succ (ih h)

theorem num_pr : Primrec num := by
  let f : ℕ → T → T := fun _ t => .lam (.lam (.var 0 ⬝ t))
  have h : Primrec₂ f := T.primrec_lam.comp
    (T.primrec_lam.comp (T.primrec_app.comp (.const _) Primrec.snd))
  apply (Primrec.nat_rec₁ (num 0) h).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (f n) ih

theorem paired_index : Primrec fun e => Nat.pair e 0 :=
  Primrec₂.natPair.comp Primrec.id (.const 0)

theorem paired_index_inj : Function.Injective fun e => Nat.pair e 0 := by
  intro i j h
  simpa only [Nat.unpair_pair] using congrArg (fun n => (Nat.unpair n).1) h

theorem endpoint_pr (a : Code) (i : Bool) :
    Primrec fun e => endpoint a i (Nat.pair e 0) :=
  T.primrec_app.comp (T.primrec_app.comp (.const _) (num_pr.comp paired_index)) (.const _)

def equation (a : Code) (e : ℕ) :=
  (endpoint a false (Nat.pair e 0),endpoint a true (Nat.pair e 0))

theorem equation_pr (a : Code) : Primrec (equation a) :=
  (endpoint_pr a false).pair (endpoint_pr a true)

theorem equation_inj (a : Code) : Function.Injective (equation a) := by
  intro i j h
  have e := congrArg Prod.fst h
  exact paired_index_inj (num_inj (T.app.inj (T.app.inj e).1).2)

theorem hardness {P : ℕ → Prop} (hp : Pi11 P) :
    ∃ f : ℕ → ℕ, Primrec f ∧ Function.Injective f ∧ ∀ n, P n ↔ Word (f n) := by
  obtain ⟨a,h⟩ := tree_hardness hp
  refine ⟨fun n => encode (equation a n),Primrec.encode.comp (equation_pr a),
    Encodable.encode_injective.comp (equation_inj a),fun n => ?_⟩
  exact (h n).trans (word_code _ _).symm

end HOmega
