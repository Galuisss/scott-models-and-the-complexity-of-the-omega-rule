import HOmega.MachineRun

namespace HOmega
namespace Run

variable {A : Nat → T} {Hit : T → List T → Nat → Prop} {L K : List T} {t : Nat}
variable {p q b x y : T}

theorem eta (h : Run A Hit p L t) (hs : Shift A Hit) :
    Run A Hit (.lam (p.ren Nat.succ ⬝ .var 0)) L t := by
  cases L with
  | cons u l =>
    apply Run.pop
    change Run A Hit ((p.ren Nat.succ).inst u ⬝ u) l t
    rw [T.inst_ren_succ]
    exact .push h
  | nil =>
    apply Run.fetch
    apply Run.pop
    change Run A Hit ((p.ren Nat.succ).inst (A t) ⬝ A t) [] (t+1)
    rw [T.inst_ren_succ]
    exact .push (h.shift hs)

/-- A simultaneous expansion, with a derivation recording which head contractions
    remain to be replayed before the next ordinary constructor. -/
inductive Replay : T → T → Prop where
  | atom : Replay .atom .atom
  | var {i} : Replay (.var i) (.var i)
  | lam {b c} : Replay b c → Replay (.lam b) (.lam c)
  | app {p q u v} : Replay p q → Replay u v → Replay (p ⬝ u) (q ⬝ v)
  | beta {b u v} : Replay (T.inst b u) v → Replay (.lam b ⬝ u) v
  | eta {p v} : Replay p v → Replay (.lam (p.ren Nat.succ ⬝ .var 0)) v

namespace Replay

theorem refl (x : T) : Replay x x := by
  induction x with
  | var => exact .var
  | atom => exact .atom
  | lam _ ih => exact .lam ih
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂

theorem one (h : One none x y) : Replay x y := by
  induction h with
  | delta e => cases e
  | beta => exact .beta (refl _)
  | eta => exact .eta (refl _)
  | lam _ ih => exact .lam ih
  | left _ ih => exact .app ih (refl _)
  | right _ ih => exact .app (refl _) ih

theorem red (h : Replay x y) : Red none x y := by
  induction h with
  | atom | var => exact .refl
  | lam _ ih => exact ih.lam
  | app _ _ ih₁ ih₂ => exact ih₁.app ih₂
  | beta _ ih => exact .step .beta ih
  | eta _ ih => exact .step .eta ih

theorem ren (h : Replay x y) (f : Nat → Nat) : Replay (x.ren f) (y.ren f) := by
  induction h generalizing f with
  | atom => exact .atom
  | var => exact .var
  | lam _ ih => exact .lam (ih _)
  | app _ _ ih₁ ih₂ => exact .app (ih₁ _) (ih₂ _)
  | beta _ ih =>
    specialize ih f
    rw [T.ren_inst] at ih
    exact .beta ih
  | @eta p v _ ih =>
    have he : (p.ren Nat.succ).ren (upRen f) = (p.ren f).ren Nat.succ := by
      rw [T.ren_ren, T.ren_ren]
      rfl
    rw [T.ren_lam, T.ren_app, he]
    exact .eta (ih f)

theorem sub (h : Replay x y) {s r : Nat → T} (g : ∀ i, Replay (s i) (r i)) :
    Replay (x.sub s) (y.sub r) := by
  induction h generalizing s r with
  | atom => exact .atom
  | @var i => exact g i
  | lam _ ih =>
    apply Replay.lam
    apply ih (s := up s) (r := up r)
    intro i
    cases i with
    | zero => exact .var
    | succ j => exact (g j).ren _
  | app _ _ ih₁ ih₂ => exact .app (ih₁ g) (ih₂ g)
  | beta _ ih =>
    specialize ih g
    rw [T.sub_inst] at ih
    exact .beta ih
  | @eta p v _ ih =>
    have he : (p.ren Nat.succ).sub (up s) = (p.sub s).ren Nat.succ := by
      rw [T.sub_ren, T.ren_sub]
      rfl
    rw [T.sub_lam, T.sub_app, he]
    exact .eta (ih g)

theorem inst (h : Replay x y) (g : Replay p q) :
    Replay (x.inst p) (y.inst q) := by
  apply h.sub (s := ext p T.var) (r := ext q T.var)
  intro i
  cases i with
  | zero => exact g
  | succ => exact .var


theorem from_app (h : Replay x (p ⬝ q)) (hs : Shift A Hit)
    (k : ∀ {u v}, Replay u p → Replay v q → Run A Hit u (v :: L) t) :
    Run A Hit x L t := by
  generalize e : p ⬝ q = y at h
  induction h with
  | app a b _ _ => cases e; exact .push (k a b)
  | beta _ ih => exact .push (.pop (ih e))
  | eta _ ih => exact (ih e).eta hs
  | atom | var | lam => cases e

theorem from_lam (h : Replay x (.lam b)) (hs : Shift A Hit)
    (k : ∀ {c}, Replay c b → Run A Hit (c.inst q) L t) :
    Run A Hit x (q :: L) t := by
  generalize e : T.lam b = y at h
  induction h with
  | lam a _ => cases e; exact .pop (k a)
  | beta _ ih => exact .push (.pop (ih e))
  | eta _ ih => exact (ih e).eta hs
  | atom | var | app => cases e

end Replay

theorem Args.red (h : Args Replay L K) : Args (Red none) L K := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons a.red ih

theorem Args.refl (L : List T) : Args Replay L L := by
  induction L with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (Replay.refl _) ih

theorem Args.snoc (h : Args Replay L K) (p : T) : Args Replay (L ++ [p]) (K ++ [p]) := by
  induction h with
  | nil => exact .cons (Replay.refl _) .nil
  | cons a _ ih => exact .cons a ih

theorem replay (h : Run A Hit y K t) (hs : Shift A Hit) (hb : Back Hit)
    (e : Replay x y) (a : Args Replay L K) : Run A Hit x L t := by
  induction h generalizing x L with
  | hit u => exact .hit (hb e.red a.red u)
  | push _ ih =>
    apply e.from_app hs
    intro u v f g
    exact ih f (.cons g a)
  | pop _ ih =>
    cases a with
    | cons f a =>
      apply e.from_lam hs
      intro c g
      exact ih (g.inst f) a
  | fetch _ ih => exact .fetch (ih e (a.snoc _))

theorem red (h : Run A Hit y L t) (hs : Shift A Hit) (hb : Back Hit)
    (e : Red none x y) : Run A Hit x L t := by
  induction e with
  | refl => exact h
  | step g _ ih => exact (ih h).replay hs hb (.one g) (.refl _)

end Run
end HOmega
