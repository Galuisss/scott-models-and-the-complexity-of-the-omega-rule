import HOmega.Solvability

namespace HOmega

namespace HeadTest
abbrev Config := T × List T

def step (c : Config) : Config :=
  T.casesOn (motive := fun _ => Config) c.1 c (fun _ => c)
    (fun b => List.casesOn (motive := fun _ => Config) c.2 (b,[])
      (fun q l => (b.inst q, l)))
    (fun p q => (p,q :: c.2))

def halt (c : Config) : Bool :=
  T.casesOn (motive := fun _ => Bool) c.1 true (fun _ => true) (fun _ => false)
    (fun _ _ => false)

def run (c : Config) : Nat → Config :=
  Nat.rec c (fun _ r => step r)

theorem run_succ (c : Config) (n : Nat) : run c (n+1) = run (step c) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih

theorem halt_head (c : Config) (h : halt c = true) : HeadRun c.1 c.2 := by
  rcases c with ⟨p,l⟩
  cases p with
  | atom => exact .atom
  | var => exact .var
  | lam | app => contradiction

theorem step_head (c : Config) (h : HeadRun (step c).1 (step c).2) : HeadRun c.1 c.2 := by
  rcases c with ⟨p,l⟩
  cases p with
  | atom => exact .atom
  | var => exact .var
  | app => exact .push h
  | lam =>
    cases l with
    | nil => exact .lam h
    | cons => exact .pop h

theorem run_head (c : Config) (n : Nat) (h : halt (run c n) = true) : HeadRun c.1 c.2 := by
  induction n generalizing c with
  | zero => exact halt_head c h
  | succ n ih =>
    rw [run_succ] at h
    exact step_head c (ih _ h)

theorem head_run {p : T} {l : List T} (h : HeadRun p l) :
    ∃ n, halt (run (p,l) n) = true := by
  induction h with
  | atom | var => exact ⟨0,rfl⟩
  | push _ ih | pop _ ih | lam _ ih =>
    obtain ⟨n,e⟩ := ih
    exact ⟨n+1,by rw [run_succ]; exact e⟩

def success (p : T) (n : Nat) := halt (run (p,[]) n) = true

theorem sol {p : T} (h : p.Ground) : Sol p ↔ ∃ n, success p n :=
  (sol_iff_head h).trans ⟨head_run,fun ⟨n,e⟩ => run_head (p,[]) n e⟩

end HeadTest
end HOmega
