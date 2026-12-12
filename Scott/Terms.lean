module

public import Scott.Numerals

@[expose] public section

/-!
K and L are the two projections. T and W in the mathematical proof are
called eta and dup below. All constructors denote untyped terms.
-/

namespace Scott.Witness

def I : T := .lam (.var 0)
def K : T := .lam (.lam (.var 1))
def L : T := .lam (.lam (.var 0))
def eta : T := .lam (.lam (.var 1 ⬝ₜ .var 0))
def dup : T := .lam (.lam ((.var 1 ⬝ₜ .var 0) ⬝ₜ (.var 1 ⬝ₜ .var 0)))

/-- λt. z I (z K (z eta (z dup ((t t) (t t))))). -/
def B : T :=
  let z := T.var 1
  let tt := T.var 0 ⬝ₜ T.var 0
  .lam (z ⬝ₜ I ⬝ₜ (z ⬝ₜ K ⬝ₜ (z ⬝ₜ eta ⬝ₜ (z ⬝ₜ dup ⬝ₜ (tt ⬝ₜ tt)))))

def R : T := .lam (B ⬝ₜ B)
def guard : T := .lam (R ⬝ₜ (.var 0 ⬝ₜ .var 0))

/-- λr n. f n (r r (succ n)) -/
def loop (f : T) : T :=
  .lam (.lam (f ⬝ₜ .var 0 ⬝ₜ (.var 1 ⬝ₜ .var 1 ⬝ₜ (NumCode.succ ⬝ₜ .var 0))))

def head : T := loop guard ⬝ₜ loop guard ⬝ₜ NumCode.num 0
def U : T := head ⬝ₜ K
def UI : T := U ⬝ₜ I

theorem closed_I : I.Closed := by simp [T.Closed, I, T.Scoped]
theorem closed_K : K.Closed := by simp [T.Closed, K, T.Scoped]
theorem closed_L : L.Closed := by simp [T.Closed, L, T.Scoped]
theorem closed_eta : eta.Closed := by simp [T.Closed, eta, T.Scoped]
theorem closed_dup : dup.Closed := by simp [T.Closed, dup, T.Scoped]
theorem closed_R : R.Closed := by simp [T.Closed, R, B, I, K, eta, dup, T.Scoped]
theorem closed_guard : guard.Closed :=
  ⟨closed_R.scoped 1, Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩
theorem closed_loop {f : T} (hf : f.Closed) : (loop f).Closed :=
  ⟨⟨hf.scoped 2, Nat.zero_lt_succ _⟩, ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩,
    NumCode.succ_closed.scoped 2, Nat.zero_lt_succ _⟩
theorem closed_head : head.Closed :=
  ((closed_loop closed_guard).app (closed_loop closed_guard)).app (NumCode.num_closed _)
theorem closed_U : U.Closed := closed_head.app closed_K
theorem closed_UI : UI.Closed := closed_U.app closed_I

end Scott.Witness
