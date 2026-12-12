import HOmega.Beta

namespace HOmega
open T

variable {p q r x y z b u v : T}

namespace Bohm

/-- Parallel β without η. -/
inductive Dev : T → T → Prop where
  | atom : Dev .atom .atom
  | var {i : Nat} : Dev (.var i) (.var i)
  | lam {b c : T} : Dev b c → Dev (.lam b) (.lam c)
  | app {p q u v : T} : Dev p q → Dev u v → Dev (p ⬝ u) (q ⬝ v)
  | beta {b c u v : T} : Dev b c → Dev u v → Dev (.lam b ⬝ u) (c.inst v)

namespace Dev

theorem refl (p : T) : Dev p p := by
  induction p with
  | atom => exact .atom
  | var => exact .var
  | lam _ ih => exact .lam ih
  | app _ _ ih ik => exact .app ih ik

theorem single (e : Beta p q) : Dev p q := by
  induction e with
  | root => exact .beta (.refl _) (.refl _)
  | lam _ ih => exact .lam ih
  | left _ ih => exact .app ih (.refl _)
  | right _ ih => exact .app (.refl _) ih

theorem red (e : Dev p q) : BetaRed p q := by
  induction e with
  | atom | var => exact .refl
  | lam _ ih => exact ih.lam
  | app _ _ ih ik => exact ih.app ik
  | beta _ _ ih ik => exact (ih.lam.app ik).trans BetaRed.beta

theorem ren (h : Dev x y) (f : Nat → Nat) : Dev (x.ren f) (y.ren f) := by
  induction h generalizing f with
  | atom => exact .atom
  | var => exact .var
  | lam _ ih => exact .lam (ih _)
  | app _ _ ih ik => exact .app (ih _) (ik _)
  | beta _ _ ih ik =>
    rw [ren_inst]
    exact .beta (ih _) (ik _)

theorem sub (h : Dev x y) {s r : Nat → T} (e : ∀ i, Dev (s i) (r i)) :
    Dev (x.sub s) (y.sub r) := by
  have lift {s r : Nat → T} (a : ∀ i, Dev (s i) (r i)) (i : Nat) : Dev (up s i) (up r i) := by
    cases i with
    | zero => exact .var
    | succ j => exact (a j).ren Nat.succ
  induction h generalizing s r with
  | atom => exact .atom
  | var => exact e _
  | lam _ ih => exact .lam (ih (lift e))
  | app _ _ ih ik => exact .app (ih e) (ik e)
  | beta _ _ ih ik =>
    rw [sub_inst]
    exact .beta (ih (lift e)) (ik e)

theorem inst (h : Dev x y) (e : Dev p q) : Dev (x.inst p) (y.inst q) := by
  apply h.sub (s := ext p T.var) (r := ext q T.var)
  intro i
  cases i with
  | zero => exact e
  | succ => exact .var

def complete : T → T
  | .atom => .atom
  | .var i => .var i
  | .lam b => .lam (complete b)
  | .app (.lam b) v => (complete b).inst (complete v)
  | .app p q => complete p ⬝ complete q

theorem triangle (h : Dev p q) : Dev q (complete p) := by
  induction h with
  | atom => exact .atom
  | var => exact .var
  | lam _ ih => exact .lam ih
  | beta _ _ ih ik => exact ih.inst ik
  | @app p q u v a _ ih ik =>
    cases p with
    | atom | var | app => exact .app ih ik
    | lam b =>
      cases a
      rw [complete] at ih
      cases ih with
      | lam e => exact .beta e ik

theorem strip (h : BetaRed p q) (e : Dev p r) :
    ∃ s, Dev q s ∧ BetaRed r s := by
  induction h generalizing r with
  | refl => exact ⟨_,e,.refl⟩
  | step a _ ih =>
    obtain ⟨_,b,c⟩ := ih (single a).triangle
    exact ⟨_,b,e.triangle.red.trans c⟩
end Dev
end Bohm

theorem BetaRed.confluent (h : BetaRed p q) (k : BetaRed p r) :
    ∃ s, BetaRed q s ∧ BetaRed r s := by
  induction k generalizing q with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,b,c⟩ := Bohm.Dev.strip h (.single a)
    obtain ⟨_,g,w⟩ := ih c
    exact ⟨_,b.red.trans g,w⟩

end HOmega
