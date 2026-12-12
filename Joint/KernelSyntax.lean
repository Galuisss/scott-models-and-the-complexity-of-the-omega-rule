import HOmega.FixedKernel
import HOmega.Hardness
import Joint.Clock

/-!
# Clocked tree kernels

Both kernels take five arguments `u f d s n`. The first is the kernel itself,
the second controls unfolding at clock `d`, and the last two are Scott numerals
for a node and a child index. A recursive call passes the next clock through
the ordinary tree program `W`. Its first argument is a constant function, so
self-application of that argument recovers the clocked call.
-/

namespace Joint

open HOmega HOmega.Encoding HOmega.T

namespace Kernel

/-- The four binders remaining after the root contraction. -/
def wrap (p : T) := lam (lam (lam (lam (var 3 ⬝ var 2 ⬝ p))))

/-- Under `λf d s n`, pass `λw. x f (σ d)` to `W`. The slot `x` is written
under the additional binder for `w`. -/
def recurse (a : Code) (i : Bool) (x : T) :=
  guard (var 1) ⬝ W a i ⬝ lam (x ⬝ var 4 ⬝ nextTick (var 3)) ⬝ var 1 ⬝ var 0

end Kernel

open Kernel

/-- The reference uses the full tree, with every edge returning to node zero. -/
def V := lam (wrap (recurse Fixed.full false (var 5 ⬝ var 5)))

/-- Mark the recursive self-application, leaving the clock parameter bound. -/
def VBody := wrap (recurse Fixed.full false atom)

namespace Kernel

/-- The tag distinguishes programs syntactically. On exit the reference starts
at the current clock, while live transitions advance it. -/
def dispatch (a : Code) (tag x : T) :=
  let s := var 1
  let g := guard s
  g ⬝ K' ⬝ tag ⬝
    (g ⬝ a.test.delay s ⬝ s ⬝ recurse a true x
      ⬝ (g ⬝ V ⬝ V ⬝ var 3 ⬝ var 2 ⬝ num 0 ⬝ num 0))

end Kernel

/-- An open tag is written in the scope of all five binders. -/
def UTag (a : Code) (tag : T) := lam (wrap (dispatch a tag (var 5 ⬝ var 5)))

def U (a : Code) (t : Nat) := UTag a (num t)
def UBody (a : Code) (t : Nat) := wrap (dispatch a (num t) atom)

variable {f x tag : T}

theorem V_safe : Safe V := by
  simp [V, wrap, recurse, Encoding.guard, I, K', nextTick, tickC, W_safe,
    Safe, etaFree, neutral]

theorem V_ready : Ready V := by
  refine ⟨⟨?_, ?_⟩, V_safe.nf⟩
  · simp [V, wrap, recurse, Encoding.guard, I, K', nextTick, tickC, Closed, Scoped,
      (W_closed _ _).scoped]
  · simp [V, wrap, recurse, Encoding.guard, I, K', nextTick, tickC, T.Pure, W_pure]

theorem VBody_closed : VBody.Closed := by
  simp [VBody, wrap, recurse, Encoding.guard, I, K', nextTick, tickC, Closed, Scoped,
    (W_closed _ _).scoped]

theorem UTag_safe (a : Code) (h : Safe tag) : Safe (UTag a tag) := by
  simp [UTag, wrap, dispatch, recurse, Encoding.guard, I, K', nextTick, tickC, W_safe,
    Safe, etaFree, neutral, h, SKI.delay_safe, V_safe, num_safe]

theorem UTag_scoped (a : Code) {n : Nat} (h : tag.Scoped (n+5)) :
    (UTag a tag).Scoped n := by
  have ht := a.test.delay_scoped (x := var 1) (n := n+5) (by simp [Scoped])
  simp [UTag, wrap, dispatch, recurse, Encoding.guard, I, K', nextTick, tickC, Scoped,
    (W_closed _ _).scoped, V_ready.1.closed.scoped, (num_closed _).scoped, ht, h]

theorem UTag_pure (a : Code) (h : tag.Pure) : (UTag a tag).Pure := by
  simp [UTag, wrap, dispatch, recurse, Encoding.guard, I, K', nextTick, tickC, T.Pure,
    W_pure, V_ready.1.pure, num_pure, a.test.delay_pure (x := var 1) trivial, h]

theorem UTag_sub (a : Code) (tag : T) (σ : Nat → T) :
    (UTag a tag).sub σ = UTag a (tag.sub (up (up (up (up (up σ)))))) := by
  simp [UTag, wrap, dispatch, recurse, Encoding.guard, I, K', (W_closed _ _).sub,
    V_ready.1.closed.sub, (num_closed _).sub]

theorem U_ready (a : Code) (t : Nat) : Ready (U a t) :=
  ⟨⟨UTag_scoped a ((num_closed t).scoped _), UTag_pure a (num_pure t)⟩,
    (UTag_safe a (num_safe t)).nf⟩

theorem UBody_closed (a : Code) (t : Nat) : (UBody a t).Closed := by
  simp [UBody, wrap, dispatch, recurse, Encoding.guard, I, K', nextTick, tickC, Closed,
    Scoped, (W_closed _ _).scoped, V_ready.1.closed.scoped, (num_closed _).scoped,
    a.test.delay_scoped (x := var 1) (n := 4) (by simp [Scoped])]

theorem V_ne_U (a : Code) (t : Nat) : V ≠ U a t := by
  intro h
  have e := T.lam.inj (T.lam.inj (T.lam.inj (T.lam.inj (T.lam.inj h))))
  cases (T.app.inj (T.app.inj e).2).2

theorem U_injective (a : Code) : Function.Injective (U a) := by
  intro i j h
  have e := T.lam.inj (T.lam.inj (T.lam.inj (T.lam.inj (T.lam.inj h))))
  exact num_inj (T.app.inj (T.app.inj (T.app.inj e).2).1).2

def runAt (x : T) (j s n : Nat) := x ⬝ gamma ⬝ tick j ⬝ num s ⬝ num n

def refWith (f : T) (j n : Nat) := V ⬝ V ⬝ f ⬝ tick j ⬝ num 0 ⬝ num n
def valueWith (f : T) (a : Code) (t j s n : Nat) :=
  U a t ⬝ U a t ⬝ f ⬝ tick j ⬝ num s ⬝ num n

def refAt (j n : Nat) := refWith gamma j n
def ref := refAt 0 0
def value (a : Code) (t j s n : Nat) := valueWith gamma a t j s n

theorem refWith_closed (hf : f.Closed) (j n : Nat) : (refWith f j n).Closed :=
  let h := V_ready.1.closed
  ((((h.app h).app hf).app (tick_closed j)).app (num_closed 0)).app (num_closed n)

theorem valueWith_closed (hf : f.Closed) (a : Code) (t j s n : Nat) :
    (valueWith f a t j s n).Closed :=
  let h := (U_ready a t).1.closed
  ((((h.app h).app hf).app (tick_closed j)).app (num_closed s)).app (num_closed n)

theorem refWith_fill (f : T) (j n : Nat) :
    (refWith atom j n).fill f = refWith f j n := by
  simp [refWith, V_ready.1.pure.fill, (tick_pure _).fill, (num_pure _).fill]

theorem valueWith_fill (f : T) (a : Code) (t j s n : Nat) :
    (valueWith atom a t j s n).fill f = valueWith f a t j s n := by
  simp [valueWith, (U_ready a t).1.pure.fill, (tick_pure _).fill, (num_pure _).fill]

theorem refAt_ground (j n : Nat) : (refAt j n).Ground :=
  let h := V_ready.1
  ((((h.app h).app gamma_ground).app (tick_ground j)).app (num_ground 0)).app (num_ground n)

theorem ref_ground : ref.Ground := refAt_ground 0 0

theorem value_ground (a : Code) (t j s n : Nat) : (value a t j s n).Ground :=
  let h := (U_ready a t).1
  ((((h.app h).app gamma_ground).app (tick_ground j)).app (num_ground s)).app (num_ground n)

end Joint
