import Joint.Bridge
import Joint.HetaTheory

/-! Reflection from the pure syntax used for Scott models. In particular
the inequations for Hη imply inequations for ordinary βη-conversion
on exactly the terms interpreted by the models. -/

namespace Joint
open HOmega

def fromScott : Scott.T → T
  | .var i => .var i
  | .lam b => .lam (fromScott b)
  | .app p q => .app (fromScott p) (fromScott q)

theorem fromScott_pure (t : Scott.T) : (fromScott t).Pure := by
  induction t <;> simp [fromScott, T.Pure, *]

theorem fromScott_trAt {t : T} (h : t.Pure) (n : Nat) : fromScott (trAt n t) = t := by
  induction t generalizing n with
  | atom => contradiction
  | var => rfl
  | app _ _ a b => exact congrArg₂ T.app (a h.1 _) (b h.2 _)
  | lam _ ih => exact congrArg T.lam (ih h (n+1))

private theorem fromScott_ren (t : Scott.T) (f : Nat → Nat) :
    fromScott (t.ren f) = (fromScott t).ren f := by
  induction t generalizing f with
  | var => rfl
  | app _ _ a b => exact congrArg₂ T.app (a f) (b f)
  | lam _ ih =>
    have e : Scott.upRen f = upRen f := by funext i; cases i <;> rfl
    simp only [Scott.T.ren_lam, fromScott, T.ren_lam, e, ih]

private theorem fromScott_sub (t : Scott.T) (s : Nat → Scott.T) :
    fromScott (t.sub s) = (fromScott t).sub (fun i => fromScott (s i)) := by
  induction t generalizing s with
  | var => rfl
  | app _ _ a b => exact congrArg₂ T.app (a s) (b s)
  | lam _ ih =>
    have e : (fun i => fromScott (Scott.up s i)) = up (fun i => fromScott (s i)) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact fromScott_ren (s i) Nat.succ
    simp only [Scott.T.sub_lam, fromScott, T.sub_lam, ih, e]

private theorem fromScott_inst (b t : Scott.T) :
    fromScott (b.inst t) = (fromScott b).inst (fromScott t) := by
  rw [Scott.T.inst, fromScott_sub, T.inst]
  congr 1
  funext i
  cases i <;> rfl

theorem fromScott_betaEta {p q : Scott.T} (e : Scott.BEtaEqv p q) :
    Heta (fromScott p) (fromScott q) := by
  induction e with
  | refl => exact .refl (fromScott_pure _)
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
  | lam _ h => exact .lam h
  | app _ _ h k => exact .app h k
  | beta =>
    rw [fromScott_inst]
    exact .beta (fromScott_pure _) (fromScott_pure _)
  | eta =>
    simp only [fromScott, fromScott_ren]
    exact .eta (fromScott_pure _)

theorem reflect_betaEta {p q : T} (hp : p.Pure) (hq : q.Pure)
    (e : Scott.BEtaEqv (toScott p) (toScott q)) : Heta p q := by
  simpa only [toScott, fromScott_trAt hp, fromScott_trAt hq] using fromScott_betaEta e

end Joint
