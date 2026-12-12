import Std

namespace HOmega

/-- Finite untyped λ-terms. A binder captures index 0 in its body. -/
inductive T where
  | atom
  | var (i : Nat)
  | lam (b : T)
  | app (p q : T)
deriving DecidableEq, Repr

infixl:70 " ⬝ " => T.app

def upRen (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f n + 1

def T.ren (f : Nat → Nat) : T → T
  | .atom => .atom
  | .var i => .var (f i)
  | .lam b => .lam (b.ren (upRen f))
  | .app p q => p.ren f ⬝ q.ren f

def ext (u : T) (s : Nat → T) : Nat → T
  | 0 => u
  | n+1 => s n

/-- Extend a simultaneous substitution under one binder, shifting all free indices. -/
def up (s : Nat → T) : Nat → T := ext (.var 0) (fun i => (s i).ren Nat.succ)

def T.sub (s : Nat → T) : T → T
  | .atom => .atom
  | .var i => s i
  | .lam b => .lam (b.sub (up s))
  | .app p q => p.sub s ⬝ q.sub s

/-- Substitute the argument for index 0 and lower all remaining free indices by one. -/
def T.inst (b u : T) := b.sub (ext u T.var)

def T.Scoped (n : Nat) : T → Prop
  | .atom => True
  | .var i => i < n
  | .lam b => T.Scoped (n+1) b
  | .app p q => T.Scoped n p ∧ T.Scoped n q

def T.Closed (t : T) := t.Scoped 0

inductive Steps {α : Type} (R : α → α → Prop) : α → α → Prop
  | refl {a} : Steps R a a
  | step {a b c} : R a b → Steps R b c → Steps R a c

def spine (p : T) : List T → T
  | [] => p
  | q :: qs => spine (p ⬝ q) qs


def T.Pure : T → Prop
  | .atom => False
  | .var _ => True
  | .lam b => b.Pure
  | .app p q => p.Pure ∧ q.Pure

/-- Substitute a closed term for the distinguished constant. -/
def T.fill : T → T → T
  | .atom, u => u
  | .var i, _ => .var i
  | .lam b, u => .lam (b.fill u)
  | .app p q, u => (p.fill u) ⬝ (q.fill u)

def T.Ground (t : T) := t.Closed ∧ t.Pure

inductive One (d : Option T) : T → T → Prop
  | delta {b} : d = some b → One d .atom b
  | beta {b u} : One d (.lam b ⬝ u) (b.inst u)
  | eta {p} : One d (.lam (p.ren Nat.succ ⬝ .var 0)) p
  | lam {b b'} : One d b b' → One d (.lam b) (.lam b')
  | left {p p' q} : One d p p' → One d (p ⬝ q) (p' ⬝ q)
  | right {p q q'} : One d q q' → One d (p ⬝ q) (p ⬝ q')

abbrev Red (d : Option T) := Steps (One d)

inductive Par (d : Option T) : T → T → Prop
  | atom : Par d .atom .atom
  | delta {b} : d = some b → Par d .atom b
  | var {i} : Par d (.var i) (.var i)
  | lam {b b'} : Par d b b' → Par d (.lam b) (.lam b')
  | app {p p' q q'} : Par d p p' → Par d q q' → Par d (p ⬝ q) (p' ⬝ q')
  | beta {b b' u u'} : Par d b b' → Par d u u' → Par d (.lam b ⬝ u) (b'.inst u')
  | eta {p p'} : Par d p p' → Par d (.lam (p.ren Nat.succ ⬝ .var 0)) p'

def Valid (d : Option T) := ∀ b, d = some b → b.Closed

def NF (t : T) := ∀ u, ¬One none t u

end HOmega
