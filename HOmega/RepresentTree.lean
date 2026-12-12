import HOmega.RepresentMathlib
import HOmega.Reduction

namespace HOmega

open Encoding
namespace Represent

open Encodable Denumerable

/-- A state carries one external index and one finite prefix. -/
def packed (e : ℕ) (l : List ℕ) := Nat.pair e (encode l)

def history (s : ℕ) := ofNat (List ℕ) s.unpair.2

def appendDigit (s n : ℕ) := packed s.unpair.1 (history s ++ [n])

private theorem history_pr : Primrec history :=
  (Primrec.ofNat _).comp (Primrec.snd.comp Primrec.unpair)

private theorem appendDigit_pr : Primrec₂ appendDigit :=
  Primrec₂.natPair.comp ((Primrec.fst.comp Primrec.unpair).comp Primrec.fst)
    (Primrec.encode.comp (Primrec.list_append.comp (history_pr.comp Primrec.fst)
      (Primrec.list_cons.comp Primrec.snd (.const []))))

@[simp] theorem packed_nil (e : ℕ) : packed e [] = Nat.pair e 0 := rfl

@[simp] theorem history_packed (e : ℕ) (l : List ℕ) : history (packed e l) = l := by
  simp [history, packed]

@[simp] theorem append_packed (e : ℕ) (l : List ℕ) (n : ℕ) :
    appendDigit (packed e l) n = packed e (l ++ [n]) := by
  simp [appendDigit, history, packed]

variable {R : ℕ → List ℕ → Prop}

/-- A single SKI program works at all external indices. -/
theorem represent_tree (hR : PrimrecRel R) :
    ∃ a : Code, (∀ e l, a.mem (packed e l) ↔ ¬ R e l) ∧
      ∀ e l n, a.next (packed e l) n = packed e (l ++ [n]) := by
  classical
  let f := fun (_ s : ℕ) => if R s.unpair.1 (history s) then 1 else 0
  have hf : Primrec₂ f := by
    have h := hR.comp (Primrec.fst.comp Primrec.unpair) history_pr
    exact Primrec.ite (h.comp Primrec.snd) (.const 1) (.const 0)
  obtain ⟨p⟩ := of_primrec₂ hf
  obtain ⟨q⟩ := of_primrec₂ appendDigit_pr
  refine ⟨makeCode p q 0, ?_, ?_⟩
  · intro e l
    change (f 0 (packed e l) = 0) ↔ ¬ R e l
    simp [f, history, packed]
  · exact append_packed

theorem packed_bar (a : Code)
    (live : ∀ e l, a.mem (packed e l) ↔ ¬ R e l)
    (step : ∀ e l n, a.next (packed e l) n = packed e (l ++ [n])) (e : ℕ) :
    (∀ g : ℕ → ℕ, ∃ n, R e (initSeg g n)) ↔ Bar a (Nat.pair e 0) := by
  rw [bar_iff]
  constructor
  · rintro h ⟨p,head⟩
    have st (j : ℕ) : p.s j = packed e (initSeg p.m j) := by
      induction j with
      | zero => exact head
      | succ j ih => rw [p.next, ih, step, initSeg]
    obtain ⟨n, hn⟩ := h p.m
    exact ((live _ _).mp ((st n) ▸ p.live n)) hn
  · intro h g
    by_contra bad
    apply h
    let p : Path a :=
      { s := fun n => packed e (initSeg g n)
        m := g
        live := fun n => (live _ _).mpr (fun hn => bad ⟨n, hn⟩)
        next := fun n => (step e (initSeg g n) (g n)).symm }
    exact ⟨p, rfl⟩

end Represent

theorem compile_pi11 {P : ℕ → Prop} (hp : Pi11 P) :
    ∃ a : Encoding.Code, ∀ e, P e ↔ Bar a (Nat.pair e 0) := by
  obtain ⟨R, hR, defP⟩ := hp
  obtain ⟨a, live, step⟩ := Represent.represent_tree hR
  exact ⟨a, fun e => (defP e).trans (Represent.packed_bar a live step e)⟩

end HOmega
