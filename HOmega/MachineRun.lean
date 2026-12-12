import HOmega.Common

namespace HOmega

/-- A finite run on a stack `L` followed by the tail of `A` starting at offset `t`.
    The constructor `fetch` moves one more element of the stream onto the end of `L`. -/
inductive Run (A : Nat → T) (Hit : T → List T → Nat → Prop) :
    T → List T → Nat → Prop where
  | hit {p L t} : Hit p L t → Run A Hit p L t
  | push {p q L t} : Run A Hit p (q :: L) t → Run A Hit (p ⬝ q) L t
  | pop {b q L t} : Run A Hit (T.inst b q) L t → Run A Hit (.lam b) (q :: L) t
  | fetch {p L t} : Run A Hit p (L ++ [A t]) (t+1) → Run A Hit p L t

namespace Run
variable {A : Nat → T} {Hit : T → List T → Nat → Prop} {p : T} {L : List T} {t : Nat}

def Shift (A : Nat → T) (Hit : T → List T → Nat → Prop) : Prop :=
  ∀ {p L t}, Hit p L t → Hit p (L ++ [A t]) (t+1)

inductive Args (R : T → T → Prop) : List T → List T → Prop where
  | nil : Args R [] []
  | cons {p q L K} : R p q → Args R L K → Args R (p :: L) (q :: K)

def Back (Hit : T → List T → Nat → Prop) : Prop :=
  ∀ {p q L R t}, Red none p q → Args (Red none) L R → Hit q R t → Hit p L t

theorem shift (h : Run A Hit p L t) (hs : Shift A Hit) :
    Run A Hit p (L ++ [A t]) (t+1) := by
  induction h with
  | hit e => exact .hit (hs e)
  | push _ ih => exact .push ih
  | pop _ ih => exact .pop ih
  | fetch e _ => exact e

end Run
end HOmega
